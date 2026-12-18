import Mathlib.Tactic
import Mathlib.Data.Real.Basic

theorem hill_nonneg (C : ℝ) (Kd : ℝ) (n : ℝ) (hC : 0 < C) (hKd : 0 < Kd) (hn : 0 < n) :
    C ^ n / (C ^ n + Kd ^ n) >= 0 := by
  intros; positivity
theorem hill_le_one (C : ℝ) (Kd : ℝ) (n : ℝ) (hC : 0 < C) (hKd : 0 < Kd) (hn : 0 < n) :
    C ^ n / (C ^ n + Kd ^ n) + Kd ^ n / (C ^ n + Kd ^ n) = 1 := by
  intros; field_simp
theorem hill_mono (C1 : ℝ) (C2 : ℝ) (Kd : ℝ) (n : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hKd : 0 < Kd) (hn : 0 < n) :
    (C2 ^ n / (C2 ^ n + Kd ^ n) - C1 ^ n / (C1 ^ n + Kd ^ n))
      * (C2 ^ n + Kd ^ n) * (C1 ^ n + Kd ^ n)
      = (C2 ^ n - C1 ^ n) * Kd ^ n := by
  intros; field_simp; ring
theorem hill_limits (C : ℝ) (Kd : ℝ) (n : ℝ) (hC : 0 < C) (hKd : 0 < Kd) (hn : 0 < n) :
    C ^ n / (C ^ n + Kd ^ n) = 1 / (1 + Kd ^ n / C ^ n) := by
  intros; field_simp
