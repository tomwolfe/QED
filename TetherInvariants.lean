import Init.Omega

-- Bound to shipped Tether kernel functions in src/tether/kernel.py.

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

def tetherOscillationCount (previous next : Nat) : Nat :=
  previous + next

theorem tether_oscillation_count_monotone
    (previous next : Nat) :
    previous <= tetherOscillationCount previous next :=
  Nat.le_add_right previous next

def tetherWallBudgetBreached (wall max : Nat) : Bool :=
  decide (max ≤ wall)

theorem tether_wall_budget_breached_iff (wall max : Nat) :
    tetherWallBudgetBreached wall max = true ↔ max ≤ wall := by
  simp [tetherWallBudgetBreached]

def tetherSendBudgetBreached (sends max : Nat) («include» : Bool) : Bool :=
  «include» && decide (max ≤ sends)

theorem tether_send_budget_breached_iff (sends max : Nat) («include» : Bool) :
    tetherSendBudgetBreached sends max «include» = true ↔
      «include» = true ∧ max ≤ sends := by
  cases «include» <;> simp [tetherSendBudgetBreached]

def tetherUsageBudgetBreached (observed ceiling : Nat) : Bool :=
  decide (ceiling ≤ observed)

theorem tether_usage_budget_breached_iff (observed ceiling : Nat) :
    tetherUsageBudgetBreached observed ceiling = true ↔ ceiling ≤ observed := by
  simp [tetherUsageBudgetBreached]

def tetherOscillationRepeated (count : Nat) : Bool :=
  decide (2 ≤ count)

theorem tether_oscillation_repeated_iff (count : Nat) :
    tetherOscillationRepeated count = true ↔ 2 ≤ count := by
  simp [tetherOscillationRepeated]
