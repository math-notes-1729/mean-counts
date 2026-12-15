"""Self-contained replay. Python >= 3.10, Lean 4.36.0, no third-party packages."""
from collections import Counter
from schedule_build import build
from hashlib import sha256
import argparse, os, re, shutil, subprocess, tempfile
from pathlib import Path
from oracle import compare
from semantic_suites import SUITES, probes, test_all

HERE=Path(__file__).resolve().parent
AX={"propext","Classical.choice","Quot.sound"}
EXAMPLES={"Examples","ExamplesII"}
def require(ok, message):
    if not ok: raise SystemExit(message)
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def audit_src(modules):
    imports = ''.join('import '+s+'\n' for s in sorted(modules))
    mods = ','.join(chr(96)+s for s in sorted(modules))
    body = '''open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mods : Array Name := #[MODULES]
  let mut authors := 0
  let mut all := 0
  for (n, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let owner := env.header.moduleNames[idx.toNat]!
      if mods.contains owner then
        if let .axiomInfo _ := info then
          throwError "project axiom {n}"
        if info.isTheorem then
          let deps ← collectAxioms n
          if deps.any fun a => !#[QUOTESpropext,QUOTESClassical.choice,QUOTESQuot.sound].contains a then
            throwError "unexpected dependency in {n} {deps}"
          all := all + 1
          if n.isInternal then
            IO.println s!"INTERNAL {owner} {n}"
          else
            authors := authors + 1
            IO.println s!"THEOREM {owner} {n}\\t{info.levelParams} {info.type}"
  IO.println s!"AUDIT {authors} {all}"
'''
    return 'import Lean\n'+imports+body.replace('MODULES',mods).replace('QUOTES',chr(96)*2)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',default=shutil.which('lean'))
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--save-types',type=Path,help='write a new digest file for comparison across drafts')
    args=parser.parse_args()
    require(args.lean and Path(args.lean).is_file(),"Use --lean /path/to/lean")
    require(1<=args.jobs<=8,'jobs must be 1 to 8')
    tool=str(Path(args.lean).resolve())
    sources=sorted(HERE.glob('*.lean'))
    names={f.stem for f in sources}
    require({'Low','MatrixCentre','LowRadius','CentrePairs','FiniteControls','CharacterPrimitive','MobiusLimit'} <= names,
            'missing matrix or phase module')
    require({'CriticalCauchy','SmallerMean','FactorEstimate','Gap','UpperSieve','Dyadic','TwoTypes','Local','Orbit','Progressions','Cubic','Composite','MeanReduction','OrderGuard','OrbitCRT','Layers','Marks','Volumes','ProductLimit','EulerRows','Ratios','BandSum','PrimeEndpoint','IntegerMean','Correction','Intervals','SieveTail','IntegralMean','TypeIIMean','FirstReduction','FirstBases','FirstDensity','MiddleRows','HarmonicTail','DivisorAverage','BlockDivisors','PairProduct','LinearBlock','WickWords'}|EXAMPLES <= names,
            'missing a required module')
    manifest=HERE/'SOURCE.sha256'
    require({'LiCell','LiGrid','LiPoint','PrimeTransfer','PrimeMesh','PrimeTotient',
             'PrimeMagnitude','PrimeWeighted','PrimeContinuity','PrimeLimit','RealSequences',
             'PrimeSaving','PrimeDistribution','PrimeRows'} <= names,
            'missing prime interval module')
    require({'CubeMean','CubeMatrix','CubeWeights','CubeKernel','CubeIntegral',
             'CubeExample','CubePhysical'} <= names,'missing matrix integral module')
    require({'CubeConclusion','CubePhysicalLimit','CubeRecover','CubeApprox','CubeWitness',
             'CubeBoundary','CubePositive','CubeRiemann','CubeOriginal','BalancedPacket',
             'BalancedCount','BalancedBox','BalancedMoment','BalancedSum','BalancedRoots'} <= names,
            'missing integral comparison or divisor window module')
    require({'BandPair','BandPairBands','BandPairCheck','BandCharge','BandMain','BandMean','BandTail',
             'SignedBezout','WindowFacts','FiniteMoment','BandRough'} <= names,'missing finite window or shared module')
    require({'BandEdge','BandMultiplier','ChargeMean','CommonLog','Concentration','FiniteTilt',
             'LogBlocks','LogBudget','LogEnvelope','LogReadings','LogWindows','PrefixAdapter',
             'PaperWindow','PublicPrefix','PrimeBits','PrimeMass','RectCover','SmoothTail','WindowBound','WindowRoom',
             'WindowSaving','WindowSizes'} <= names,'missing short-window or prefix comparison module')
    require({'LabelLift','LabelTable'} <= names,'missing label modules')
    require(manifest.is_file(),'missing formal source manifest')
    files={f.name:f for f in sources+sorted(HERE.glob('*.py'))}
    lines=manifest.read_text('utf8').splitlines()
    pinned={line[66:]:line[:64] for line in lines}
    require(len(pinned)==len(lines) and {n:digest(f) for n,f in files.items()}==pinned,
            'source manifest mismatch')
    with tempfile.TemporaryDirectory(prefix='lean-',dir=HERE) as wd:
        folder=Path(wd)
        env=os.environ.copy()
        env['LEAN_PATH']=wd
        for key in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_ABORT_ON_PANIC'):
            env.pop(key,None)
        def run(*argv):
            p=subprocess.run([tool,*argv],cwd=wd,env=env,stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
            require(p.returncode==0 and 'sorryAx' not in p.stdout and 'error:' not in p.stdout,
                    f'Lean failure {argv} ({p.returncode})\n'+p.stdout[:4000])
            return p.stdout.strip()
        version=run('--version')
        print(version,flush=True)
        require('version 4.36.0,' in version,'This release requires Lean 4.36.0')
        deps={}
        for p in sources:
            code=p.read_text('utf8')
            # Exclude documentation comments, e.g. MeanReduction's statement
            # of what is still unproved. The independent kernel audit is on
            # the actual imported declarations, not on the stripped text.
            body=re.sub(r'/-(?:!|-)\s.*?-/', ' ', code, flags=re.S)
            require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|extern)\b',body),
                    p.name+' contains a prohibited token')
            deps[p.stem]=set(re.findall(r'^import +(\w+)\s*$',code,re.M))-{'Std'}
            require(deps[p.stem] <= names-EXAMPLES,p.name+' has missing dependencies')
            shutil.copyfile(p,folder/p.name)
        def compile_module(name):
            files=[] if name in EXAMPLES else ['-o',name+'.olean']
            out=run('-DwarningAsError=true',*files,name+'.lean')
            if name in EXAMPLES: return compare(out,name=='ExamplesII')
            lines=out.splitlines()
            expected=(folder/(name+'.lean')).read_text('utf8').count('#print axioms ')
            require(expected==len(lines) and expected>0, f'{name} output mismatch\n'+out[:1000])
            for line in lines:
                r=re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
                require(r and (not r[2] or set(r[2].split(', '))<=AX),line)
            return out
        levels,reports=build(deps,args.jobs,compile_module)
        for batch in levels:
            print('PASS '+' '.join(batch),flush=True)
        libs=names-EXAMPLES
        (folder/'AuditAll.lean').write_text(audit_src(libs),encoding='utf8')
        audit=run('-DwarningAsError=true','AuditAll.lean').splitlines()
        require(audit and re.fullmatch(r'AUDIT \d+ \d+',audit[-1]),'bad audit output')
        found,internal=Counter(),Counter()
        statements={}
        for line in audit[:-1]:
            parts=line.split(maxsplit=2)
            require(len(parts)==3 and parts[0] in {'THEOREM','INTERNAL'},line)
            counts=found if parts[0]=='THEOREM' else internal
            counts[parts[1]]+=1
            if parts[0]=='THEOREM':
                name,sep,signature=parts[2].partition('\t')
                require(sep and signature and name not in statements, 'bad theorem signature '+name)
                statements[name]=sha256(signature.encode()).hexdigest()
        index=''.join(f'{statements[n]}  {n}\n' for n in sorted(statements)).encode()
        covered=set(found)|set(internal)
        require(covered==libs,'module mismatch: '+str(sorted(covered^libs)))
        # Both entry modules contain private lemmas and kernel examples only.
        require(libs-set(found)=={'Low','MatrixCentre'},
                'unexpected modules without public theorems: '+str(sorted(libs-set(found))))
        require(audit[-1]==f'AUDIT {sum(found.values())} {sum(found.values())+sum(internal.values())}',
                'inconsistent theorem counts')
        for name in sorted(libs):
            print(f'{name} {digest(HERE/(name+".lean"))} ({found[name]} non-internal theorem declarations, {internal[name]} internal)')
            print(reports[name])
        for k in sorted(EXAMPLES):print(reports[k])
        require(all(digest(f)==digest(folder/f.name) for f in sources),'source changed during check')
        test_all(folder,run,args.jobs,probes(SUITES))
        from label_tests import probes as label_probes
        label_probes(folder,tool)
        require({n:digest(f) for n,f in files.items()}==pinned,'sources changed during replay')
        if args.save_types:
            with args.save_types.open('xb') as fh:
                fh.write(index)
        print('PASS all module imports and transitive theorem dependencies')
        print('Public theorem type index SHA-256',sha256(index).hexdigest())
        print('Allowed axioms: '+', '.join(sorted(AX)))
        print(f'{len(libs)} modules, {sum(len(reports[k].splitlines()) for k in libs)} named axiom reports')
        print(audit[-1]+' (non-internal, total including generated and private theorems)')
        print('Formal scope is specified in ../SEMANTICS.md. Analytic assumptions are not discharged by this test.')

if __name__=='__main__':main()
