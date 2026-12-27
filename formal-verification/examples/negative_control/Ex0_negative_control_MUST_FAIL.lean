import FV002
/- Negative control: this wrong claim (γmin = 1/4 < c/2, so the set is NOT empty) must be rejected by Lean. -/
theorem ex0_wrong : FV002.Reach 1 (1/4) none = ∅ :=
  FV002.reach_empty (by norm_num) (by norm_num) (by norm_num)
