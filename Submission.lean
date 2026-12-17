/- Jerry Jiaheng Chen (@CubeJerry) is the primary author of this submission,
with assistance from Antigravity (Google DeepMind).

Builds on Luka Spinoti's joint count (Submission/Joint), Max Petersen's repair
and localization refinements (Submission/Math115), EcoDataLab's ideal-chain
formalization, and OpenAI result #115 (Submission/OAI).
See README.md, NOTICE, and LICENSE. -/
/- Copyright (c) 2026 Jerry Jiaheng Chen (@CubeJerry). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Breakthrough.TightBound

theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((1288 : ℚ) / 1) := by
  intro I J _ _ _ _ r c htotal H
  have h : (((1288 : ℚ) / 1 : ℚ) : ℝ) = 1288 := by norm_num
  rw [h]
  exact Breakthrough.TightBound.feasible_bound_1288 r c htotal H

#print axioms Race.bound
