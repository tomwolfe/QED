import Init.Omega

theorem tether_budget_accounting (spent wall max : Nat)
    (h : spent + wall <= max) : spent <= max :=
  Nat.le_trans (Nat.le_add_right spent wall) h

theorem tether_retry_bounds (attempts max : Nat)
    (h : attempts < max) : attempts + 1 <= max :=
  Nat.succ_le_of_lt h

theorem tether_objective_vector_computation (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← Nat.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [Nat.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Nat.add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← Nat.add_assoc a c (b + d)]

theorem tether_kill_rate_arithmetic (killed survived : Nat) :
    killed <= killed + survived :=
  Nat.le_add_right killed survived
