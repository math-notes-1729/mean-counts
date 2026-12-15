"""Dependency scheduling shared by clean replay and local development.

Keep the transcript in canonical topological layers, while releasing each
task as soon as its own prerequisites succeed. Prefer the longest remaining
path, breaking ties by name. No persisted scheduling state or clock inputs.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter


def layers(deps):
    graph = TopologicalSorter(deps)
    graph.prepare()
    while graph.is_active():
        batch = sorted(graph.get_ready())
        yield batch
        graph.done(*batch)


def build(deps, jobs, compile_one):
    if any(k not in deps for parents in deps.values() for k in parents):
        raise ValueError("unknown dependency")
    # Reject cycles before running any compiler. The height of a node
    # includes its longest chain of dependents, including the node itself.
    levels = list(layers(deps))
    height = dict.fromkeys(deps, 1)
    for level in reversed(levels):
        for name in level:
            for parent in deps[name]:
                height[parent] = max(height[parent], 1 + height[name])
    graph = TopologicalSorter(deps)
    graph.prepare()
    ready, running, results = [], {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            ready.sort(key=lambda k: (height[k], k))
            while ready and len(running) < jobs:
                name = ready.pop()
                running[pool.submit(compile_one, name)] = name
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                results[name] = future.result()
                graph.done(name)
    return levels, results
