/-!
# Live-Demo: `double`

Zuerst die Funktion, die eine natürliche Zahl verdoppelt.
Danach der Beweis, dass für jedes `n` wirklich das Doppelte herauskommt.
-/

namespace LiveDemo

def double : Nat → Nat
  | 0 => 0
  | Nat.succ n => Nat.succ (Nat.succ (double n))

#eval double 0
#eval double 3

theorem double_eq_add (n : Nat) : double n = n + n := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [double]
    rw [ih]
    rw [Nat.succ_add]
    rw [Nat.add_succ]

end LiveDemo
