module

public import ThinTrees.Restarts
public import ThinTrees.SiteInitial

@[expose] public section

/-! # Lemma 2.1 from center selection on the refined family -/

noncomputable section
namespace ThinTrees
open Filter

theorem responses_of_centers (nw : TreePackingTheorem) {C : ℝ}
    (hC : 0 ≤ C) (hc : Form.Centers C) : ResponseConstruction := by
  refine ⟨200, by norm_num, ?_⟩
  obtain ⟨K,hK,hm⟩ := Marked.Instance.marked 100 (by norm_num)
  filter_upwards [Form.eventually_small hC hK,Site.saving,Site.tau_small,
    Site.Demand.metric_tests]
    with t hsmall hk ht tests
  intro n m hn G x _ T
  obtain ⟨_,P,hs,hr,hb,hsub,hg⟩ := initial_sites nw hn ht.1 T
  obtain ⟨D⟩ := Refined.of_initial P hs hr hb hsub hg
  obtain ⟨A,k,run⟩ := D.run hn (Site.canSplit nw ht.1 ht.2) tests hk.1 hk.2 hsmall hK hm hc
  obtain ⟨r,hr',hrt,hs',_⟩ := A.minimum_strength hn ht.1
  exact ⟨A.pool,r,hr',hrt,hs',run.result.1⟩

end ThinTrees
