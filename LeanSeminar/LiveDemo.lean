namespace LiveDemo

def double : Nat → Nat
  | 0 => 0
  | Nat.succ n => Nat.succ (Nat.succ (double n))

#eval double 0
#eval double 3
#print axioms double

theorem double_eq_add (n : Nat) : double n = n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [double]
    rw [ih]
    rw [Nat.succ_add]
    rw [Nat.add_succ]

theorem double_eq_add_sry (n : Nat) : double n = n + n := by
  sorry

end LiveDemo
