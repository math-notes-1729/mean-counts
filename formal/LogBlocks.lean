import Std
/-! Integer and rational budgets for the short-window power saving.
Selected fixed statements from the batch checker, checked again here. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Egyptian.LogBlocks

theorem block_budget {j : Nat} (h : 1000 ≤ j) : 4*((j/1000+1)*2) ≤ j/40 := by
  omega
#print axioms block_budget

theorem root_budget (j : Nat) : j+1 ≤ (j/1000+1)*1000 := by
  omega
#print axioms root_budget

theorem band_height (j : Nat) : 10*(j/40) + j/2 ≤ j := by
  omega
#print axioms band_height

theorem log_width (j : Nat) : j+1 ≤ 2*(j/2)+4 := by
  omega
#print axioms log_width

theorem small_root {j : Nat} (h : 1000 ≤ j) : j/1000+1 ≤ j := by
  omega
#print axioms small_root

theorem enough_room {a b h : Nat} (bound : 2*h ≤ min a b) : h+(a+b)/4 ≤ max a b := by
  omega
#print axioms enough_room

theorem large_box {a b h : Nat} (l : 10 ≤ h) (u : h ≤ min a b) : 20 ≤ a+b := by
  omega
#print axioms large_box

theorem base_slack {m : Nat} (h : 4 ≤ m) : 2*(m+1) ≤ 4*m := by
  omega
#print axioms base_slack


theorem width_exponent {w u : Nat} (h : 16*w^2 ≤ 2^4*u) : w^2 ≤ u := by
  omega
#print axioms width_exponent

theorem tail_block : (32/33:Rat)^32 * 2 ≤ 1 := by
  decide +kernel
#print axioms tail_block

theorem density_block : (5/6:Rat)^4 * 2 ≤ 1 := by
  decide +kernel
#print axioms density_block

end Egyptian.LogBlocks
