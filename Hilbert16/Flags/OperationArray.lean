module

public import Hilbert16.Flags.RawConvolution
public import Hilbert16.Flags.ApplyOperation
public import Hilbert16.Flags.TreeSubstitution

@[expose] public section

/-! The actual Taylor transitions have the canonical formal substitution array. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.Tree
open Flags Exponent Generated
variable {n q : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type*} [CommRing R] (φ : Read J R)

theorem formal_nonnegative {D : Tree n Y q} (hl : D.Legal J) (hd : D.Clean) :
    (D.formal φ).Nonnegative := by
  induction q with
  | zero => exact fun a h => (h.ne (Subsingleton.elim _ _)).elim
  | succ q ih =>
    rw [Series.nonnegative_iff_children,formal_child φ hl 0]
    refine ⟨fun t ht => ?_,ih (hl.unroll.2 0) hd.2⟩
    rw [formal_child φ hl t,hl.unroll.1 t (fun h => ht.not_ge (hd.1 h)),formal_zero]

theorem formal_lift {D : Tree n Y q} (hl : D.Legal J) :
    (D.lift.formal φ).outer = Series.single 0 (D.formal φ) := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_outer,formal_child φ hl.lift,Series.coeff_single]
  by_cases he : e = 0
  · simp [he,lift,next]
  have ht : head e ≠ 0 := fun h => he (by rw [← rate_head e,h,rate_zero])
  simp [he,lift,next,ht]

theorem formal_increment {D : Tree n Y (q+1)} (hl : D.Legal J) :
    (D.increment.formal φ).outer = (D.formal φ).increments := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_outer,formal_child φ hl.increment,Series.increments,Series.coeff_sub,
    Series.coeff_outer,formal_child φ hl,Series.coeff_single]
  by_cases he : e = 0
  · simp [he,increment,next,formal_child φ hl]
  have ht : head e ≠ 0 := fun h => he (by rw [← rate_head e,h,rate_zero])
  simp [he,increment,next,ht]

theorem formal_mixed {D : I → Tree n Y (q+1)} {C : Tree n Y q}
    (hl : ∀ j, (D j).Legal J) (hC : C.Legal J) (w : List I) :
    ((mixed D C w).formal φ).outer =
      Spectrum.term (Series.single 0 (C.formal φ)) (fun i => ((D i).formal φ).increments) w := by
  induction w with
  | nil => exact formal_lift φ hC
  | cons i w ih =>
    rw [mixed,formal_product φ (hl i).increment (legal_mixed D hl hC w),Series.outer_mul,
      formal_increment φ (hl i),ih,Spectrum.term]

variable [Fintype I] [DecidableEq I]

theorem formal_terms {D : I → Tree n Y (q+1)} {H : List I → Tree n Y q}
    (hd : ∀ i, (D i).Clean) (hl : ∀ i, (D i).Legal J) (hH : ∀ w, (H w).Legal J)
    (V : Point n Y → ℂ) (S : Spectrum 1) (hS : ∀ i, S.Increment ((D i).formal φ).increments) :
    (((local_terms D H hd).collect V).formal φ).outer =
      S.compose (fun w => (H w).formal φ) (fun i => ((D i).formal φ).increments) := by
  let h := local_terms D H hd
  have hk (w) : (terms D H w).Legal J := legal_mixed D hl (hH w) w
  refine Series.ext fun a => ?_
  let W := h.index (head a) ∪ S.words I a
  rw [Series.coeff_outer,formal_child φ (h.legal_collect hk)]
  change (sum (h.index (head a)) (fun w => (terms D H w).next (head a))).formal φ = _
  rw [formal_sum φ _ (fun w _ => (hk w).unroll.2 _),Spectrum.compose,
    S.coeff_evaluate_of_subset (fun _ => S.on_single _) hS a W Finset.subset_union_right,Series.coeff_sum]
  have he (w) : (Spectrum.term (Series.single 0 ((H w).formal φ))
      (fun i => ((D i).formal φ).increments) w).coeff a = ((terms D H w).next (head a)).formal φ := by
    rw [← formal_mixed φ hl (hH w),Series.coeff_outer]
    exact formal_child φ (hk w) _
  simp_rw [he]
  refine Finset.sum_subset Finset.subset_union_left fun w _ hn => ?_
  rw [(hk w).unroll.1 _ (fun hm => hn ((h.mem_index _ _).mpr ⟨_,hm,le_rfl⟩)),formal_zero]

theorem formal_operation {D : I → Tree n Y q} {F : (I → ℂ) → ℂ} {U : Set (I → ℂ)}
    (hl : ∀ i, (D i).Legal J) (hd : ∀ i, (D i).Clean) (ht : MapsTo (tipFeed D) J U)
    (ha : AnalyticOnNhd ℂ F U) :
    (operation D hd F).formal φ =
      Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D)) (fun i => (D i).formal φ)
        (fun i => formal_nonnegative φ (hl i) (hd i)) F := by
  induction q generalizing F with
  | zero => exact formal_tip φ ((legal_operation D hd F hl ht ha) true)
  | succ q ih =>
    let X := fun i => (D i).formal φ
    have hx (i) : (X i).Nonnegative := formal_nonnegative φ (hl i) (hd i)
    let S := Series.current X hx
    have hs := Series.current_inc X hx
    let G := fun w => operation (centers D) (fun i => (hd i).2) (divided F w)
    have hg (w) : (G w).Legal J := legal_operation _ _ _ (fun i => (hl i).unroll.2 _) ht (analytic_divided ha w)
    have he (w) : (G w).formal φ = Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D))
        (fun i => (X i).child 0) (fun i => (hx i).zero_child) (divided F w) := by
      have h₀ : (fun i => (X i).child 0) = fun i => (centers D i).formal φ :=
        funext fun i => formal_child φ (hl i) 0
      simp only [h₀]
      exact ih (fun i => (hl i).unroll.2 0) (fun i => (hd i).2) ht (analytic_divided ha w)
    apply (Series.parentEquiv q R).injective
    change (((local_terms D G hd).collect (F ∘ feed D)).formal φ).outer =
      (Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D)) X hx F).outer
    rw [formal_terms φ hd hl hg _ S hs,Series.treeApply_succ _ _ X hx F S hs]
    simp only [he]
    rfl

end Hilbert16.Transfer.Tree
