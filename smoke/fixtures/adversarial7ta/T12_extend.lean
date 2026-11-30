-- ta7 probe T12: the documented way to extend `decreasing_trivial`
macro_rules | `(tactic| decreasing_trivial) => `(tactic| simp_wf; omega)

def halve : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halve (n / 2 + 1) + 1
termination_by n => n

theorem halve_zero : halve 0 = 0 := by
  simp [halve]
