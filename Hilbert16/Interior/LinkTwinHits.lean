module

public import Hilbert16.Interior.LinkTwinRoom

@[expose] public section

/-! # Independent annulus arguments along the selected samples -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {D : Cone m n} (U : Units D) {p : Q} {f : Arg Q m n → ℝ} {r d : ℝ}
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q m n}

structure Hits (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q m n)
    (D : Cone m n) (p : Q) (d : ℝ) : Prop where
  data : Relax.Hits C q (p,0) d
  cone : ∀ᶠ i in atTop, (hits C q i).1.2.2 ∈ D.region.U

omit [FiniteDimensional ℝ Q] in
theorem split {x : Point Q m n} (h : dist (Relax.keyMap x) ((p,0),0,0) ≤ d) :
    (dist x.1.1.1 p ≤ d ∧ ‖x.1.1.2‖ ≤ d) ∧ ‖x.1.2.1‖ ≤ d ∧ |x.2| ≤ d := by
  change dist ((x.1.1,x.1.2.1,x.2) : Arg Q m n) ((p,0),0,0) ≤ d at h
  simpa only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs] using h

theorem Hits.key (h : Hits C q D p d) :
    ∃ K : Key C q join (Dual.form (coordinates Q) (Ix m n)), dist K.value (p,0,0) ≤ d := by
  have ht : ∀ᶠ i in atTop, dist (join (hits C q i)) (p,0,0) ≤ d := by
    filter_upwards [h.data] with i hi
    obtain ⟨⟨hp,ha⟩,hb,hz⟩ := split hi.1
    simp only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
    refine ⟨hp,(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)).mpr ?_,hz⟩
    rintro (j|j)
    · exact (norm_le_pi_norm (hits C q i).1.1.2 j).trans ha
    exact (norm_le_pi_norm (hits C q i).1.2.1 j).trans hb
  have hi : ∀ᶠ i in atTop, ‖join (hits C q i)‖ ≤ d + ‖((p,0,0) : Coord Q m n)‖ :=
    ht.mono fun _ h => (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact h) _)
  obtain ⟨K⟩ := Links.key C q join (Dual.form (coordinates Q) (Ix m n)) hi
  exact ⟨K,le_of_tendsto ((limit_hits C q K.limit).dist tendsto_const_nhds) ht⟩

theorem Hits.lt (h : Hits C q D p d) :
    ∀ᶠ i in atTop, 0 < L (hits C q i) ∧ 0 < W (hits C q i) ∧ W (hits C q i) < D.high*L (hits C q i) := by
  filter_upwards [h.cone] with i hi
  obtain ⟨h₁,h₂,h₃,_⟩ := (D.mem_region _).mp hi
  exact ⟨h₁,(mul_nonneg D.nonneg h₁.le).trans_lt h₂,h₃⟩

theorem Hits.bounded (h : Hits C q D p d) (hl : low C q L) :
    ∃ M, ∀ᶠ i in atTop, ‖hits C q i‖ ≤ M := by
  refine h.data.bounded hl ?_
  obtain ⟨a,ha⟩ := hl
  refine ⟨|D.high| *a,?_⟩
  filter_upwards [h.lt,ha] with i hi ha
  exact hi.2.2.le.trans (mul_le_mul (le_abs_self _) ha hi.1.le (abs_nonneg _))

def gap (G : Room U f p r) := min G.cap (r/size D)

omit [FiniteDimensional ℝ Q] in
theorem gap_pos (G : Room U f p r) : 0 < gap U G :=
  lt_min G.pos (div_pos G.radius (Real.exp_pos _))

theorem Hits.good (h : Hits C q D p d) (G : Room U f p r) (hd : d < gap U G)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) {s : ℝ}
    (hs : Tendsto (fun x => scaled U (arg C q x)/L (arg C q x)) (near C (Point Q m n)) (𝓝 s)) :
    Enough U s ∧ ∀ᶠ x in near C (Point Q m n), Good D f r (arg C q x) := by
  have hh := limits U h.cone (limit_hits C q (k := fun y => U.s*y.1.2.2.2/y.1.2.2.1) hs)
  obtain ⟨K,hk⟩ := h.data.key
  have ht := (K.limit.dist tendsto_const_nhds).eventually_lt_const (hk.trans_lt hd)
  have hW := h.data.positive zero_lt_one W (h.lt.mono fun _ h => h.2.1.le)
  have hL := (high C q L T).eventually_gt_atTop 0
  have hF := fast_bound U (y := fun x => (arg C q x).1.2.2) hL hs hh
  refine ⟨hh,?_⟩
  filter_upwards [hL,hW,hF,ht] with x hL hW hF ht
  obtain ⟨⟨hp,ha⟩,hb,hz⟩ := split ht.le
  have hc : gap U G ≤ G.cap := min_le_left _ _
  exact solve U G _ _ (hz.trans hc) (hp.trans (hc.trans G.small))
    ((le_div_iff₀ (Real.exp_pos _)).mp (ha.trans (min_le_right _ _))) (hb.trans hc) hL.le hW hF

end Hilbert16.Interior.Links.Twin
