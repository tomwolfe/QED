import Mathlib.Tactic
import Mathlib.Data.Real.Basic

theorem qed_goal (A_central : ℝ) (Kp_muscle : ℝ) (Q_muscle : ℝ) (V_central : ℝ) (hKp_muscle : 0 < Kp_muscle) (hQ_muscle : 0 < Q_muscle) (hV_central : 0 < V_central) (hnA_central : 0 ≤ A_central) : (Q_muscle / (V_central * Kp_muscle)) * A_central >= 0 := by
  intros; positivity
