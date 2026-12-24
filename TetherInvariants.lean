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

def tetherRetryAllowed (attempt maxAttempts : Nat) : Bool :=
  decide (attempt < maxAttempts)

theorem tether_retry_allowed_iff (attempt maxAttempts : Nat) :
    tetherRetryAllowed attempt maxAttempts = true ↔
      attempt < maxAttempts := by
  simp [tetherRetryAllowed]

theorem tether_retry_allowed_succ (attempt maxAttempts : Nat)
    (h : tetherRetryAllowed attempt maxAttempts = true) :
    attempt + 1 <= maxAttempts :=
  Nat.succ_le_of_lt ((tether_retry_allowed_iff attempt maxAttempts).mp h)

def tetherKillRateDenominator (killed survived : Nat) : Nat :=
  killed + survived

theorem tether_kill_rate_denominator_ge_killed
    (killed survived : Nat) :
    killed <= tetherKillRateDenominator killed survived :=
  Nat.le_add_right killed survived

def tetherBudgetRemaining (spent limit : Nat) : Nat := limit - spent

theorem tether_budget_remaining_zero_when_spent_exceeds
    (spent limit : Nat) (h : limit <= spent) :
    tetherBudgetRemaining spent limit = 0 :=
  Nat.sub_eq_zero_of_le h

def tetherOscillationCount (previous next : Nat) : Nat :=
  previous + next

theorem tether_oscillation_count_monotone
    (previous next : Nat) :
    previous <= tetherOscillationCount previous next :=
  Nat.le_add_right previous next
