module

public import Hilbert16.Interior.LinkTrim
public import Hilbert16.Interior.LinkKit

@[expose] public section

/-! # A uniform buffer in the bounded independent arguments -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O : Domain Q} {K : Set Q} {ρ R : ℝ}
    (G : B.Kit O K ρ R) {d : ℝ} {x : Model.Point Q n} {b : Bool}

def slot (i : Fin 5) : Model.Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := Model.slots i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem bounded_key (hd : 0 ≤ d) : dist (key x) (Anchor p) ≤ d ↔ dist x.1.1 p ≤ d ∧ ‖x.1.2.1‖ ≤ d ∧
    |Model.slots 1 x| ≤ d ∧ |Model.slots 2 x| ≤ d ∧ |Model.slots 3 x| ≤ d ∧ |x.2| ≤ d := by
  unfold Anchor
  simp only [key,Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs,pi_norm_le_iff_of_nonneg hd,
    Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto

omit [FiniteDimensional ℝ Q] in
theorem key_close (hs : K ⊆ closedBall p d) (hd : ρ ≤ d) (hx : x ∈ (G.domain b).U) :
    dist (key x) (Anchor p) ≤ d := by
  obtain ⟨hx,h₃,_⟩ := (G.mem_domain _ _).mp hx
  obtain ⟨hv,ha,_,_,_,h₁,h₂,hz⟩ := Model.domain_sub O G.subset G.pos hx
  have hv' := G.small.trans hd
  exact (bounded_key (G.pos.le.trans hv')).mpr ⟨mem_closedBall.mp (hs hv),ha.trans hv',h₁.trans hv',
    h₂.trans hv',h₃.le.trans hv',hz.trans hv'⟩

omit [FiniteDimensional ℝ Q] in
theorem in_domain (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hk : dist (key x) (Anchor p) ≤ d) (hL : 1 < Model.slots 0 x) : freeze x ∈ (G.domain true).U := by
  obtain ⟨hv,ha,h₁,h₂,h₃,hz⟩ := (bounded_key (dist_nonneg.trans hk)).mp hk
  refine (G.mem_domain _ _).mpr ⟨(Model.mem_domain O G.pos _).mpr ?_,h₃.trans_lt hd,?_⟩
  · exact ⟨hs (mem_closedBall.mpr hv),ha.trans_lt hd,zero_lt_one.trans hL,zero_lt_one,
      ((h₃.trans_lt hd).trans_le G.one).trans one_lt_two,h₁.trans_lt hd,h₂.trans_lt hd,hz.trans_lt hd⟩
  change 0 < Model.slots 0 x - 1/2
  linarith

omit [FiniteDimensional ℝ Q] in
theorem bounded_input {M N : ℝ} (hM : ∀ u ∈ K, ‖u‖ ≤ M)
    (hx : x ∈ (smallDom b G).U) (hL : Model.slots 0 x ≤ N) :
    ‖x‖ ≤ max M (max N 2) := by
  have hw : Model.slots 4 x < 2 := sub_pos.mp hx.2
  let c := max M (max N 2)
  have h₂ : 2 ≤ c := (le_max_right N 2).trans (le_max_right _ _)
  have hc : G.cap ≤ c := G.one.trans ((show (1:ℝ) ≤ 2 by norm_num).trans h₂)
  obtain ⟨hv,ha,hl,hw',h₃,h₁,h₂',hz⟩ := Model.domain_sub O G.subset G.pos hx.1.1.1
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  refine ⟨⟨(hM _ hv).trans (le_max_left _ _),ha.trans hc,?_⟩,hz.trans hc⟩
  apply (pi_norm_le_iff_of_nonneg (G.pos.le.trans hc)).mpr
  intro i
  change |Model.slots i x| ≤ c
  fin_cases i
  · change |Model.slots 0 x| ≤ c
    rw [abs_of_nonneg hl]
    exact (hL.trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact h₁.trans hc
  · exact h₂'.trans hc
  · exact h₃.trans h₂
  · change |Model.slots 4 x| ≤ c
    rw [abs_of_nonneg hw']
    exact hw.le.trans h₂

end Hilbert16.Interior.Links.Normal
