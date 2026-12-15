/- Luka Spinoti (@LSpinoti) is the primary author of this submission,
with assistance from OpenAI Codex.

Adapted from Max Petersen's Submission.lean (eb66b445).
This version uses the current two-parameter statement and a joint count
of the small cells and the donor rectangle. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Joint.Bound
import Submission.Joint.QuarterOnly

theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((10000 : ℚ) / 1) := by
  intro I J _ _ _ _ r c htotal H
  have h : (((10000 : ℚ) / 1 : ℚ) : ℝ) = 10000 := by norm_num
  rw [h]
  exact Math115.Joint.feasible_bound r c htotal H

#print axioms Race.bound
