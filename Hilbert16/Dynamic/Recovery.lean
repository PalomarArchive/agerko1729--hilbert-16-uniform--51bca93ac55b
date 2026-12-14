module

public import Hilbert16.Dynamic.Fixed

@[expose] public section

/-! Core and whole-band recovery on a moving family. In the residual
for a given coefficient, only that coefficient has to be regular
in the ordinary argument on every band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {ord : β × ℂ → Y} {D : Tree n Y q} {h : q ≤ n+1} {e : Exponent q}

lemma legal_erase (hl : D.Legal J) (h : q ≤ n+1) (e : Exponent q) : (D.eraseAt h e).Legal J := by
  apply Tree.legal_sum
  intro a _
  cases a
  · exact Tree.legal_atom _ _ (fun _ hx => (hl.analytic_array _ _ hx).neg)
  exact hl

lemma Boundary.erase (hb : T.Boundary ord D h) (hl : D.Legal J) : T.Boundary ord (D.eraseAt h 0) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,?_⟩
    · unfold SideLimit
      rw [T.sideError_clear h hl]
      exact hb.1
    rw [Tree.erase_zero_next]
    exact ih hb.2 (hl.unroll.2 0)

variable [m.NeBot]
lemma NearFits.erase_motion [Driven drift] (hd : T.NearFits ord D h) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.OnBand ord K 0) (hA : 0 < A) (hg : ∀ i, T.Regular i 0 (T.zone i) (D.array e.toList ∘ ord)) :
    T.NearFits ord (D.eraseAt h e) h := by
  have ha : AnalyticOnNhd ℂ (-(D.array e.toList)) J := fun _ hx => (hl.analytic_array _ _ hx).neg
  exact hd.plus (T.fits_atom_motion h e hA ho (ha.mono hk) (fun i => (hg i).negate)).near hl (Tree.legal_atom h e ha)

lemma FixedNear.erase_motion [Driven drift] (hd : T.FixedNear ord D h) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.OnBand ord K 0) (hA : 0 < A) (hg : ∀ i, T.Regular i 0 (T.zone i) (D.array e.toList ∘ ord)) :
    T.FixedNear ord (D.eraseAt h e) h := by
  have ha : AnalyticOnNhd ℂ (-(D.array e.toList)) J := fun _ hx => (hl.analytic_array _ _ hx).neg
  exact hd.plus (fixed_atom_motion h e hA ho (ha.mono hk) (fun i => (hg i).negate)) hl (Tree.legal_atom h e ha)

variable {D : Tree n Y (n+1)} {e : Exponent (n+1)} {d : ℕ}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot] in
lemma NearFits.passable (hd : T.NearFits ord D le_rfl) (J : Set Y) :
    T.Passable (T.bands ord J D) (Fin.last n) 0 [] (T.eval ord D.root) := by
  refine ⟨by simp,Eventually.of_forall fun _ => trivial,hd.1.whole,?_⟩
  rw [(T.match_bands D J ord).root]
  exact Eventually.of_forall fun _ _ _ _ => rfl

theorem core_motion [Driven drift] (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : D.Legal J) (hd : T.NearFits ord D le_rfl) (hf : T.FixedNear ord D le_rfl)
    (he : Tree.First J D e 0 d) :
    Tendsto (T.eval ord (fun x => (powerFn e x)⁻¹ * D.root x)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  have hh : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have ht := ((hd.leaf hl hk ho hh he).normalized (hf.expands hl hk ho) (hd.passable J)).2
  rw [zero_add] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  rw [Pi.mul_apply,Moving.factors_inverse (ord := ord)]
  rfl

theorem residual_motion [Driven drift] (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hA : 0 < A)
    (hl : D.Legal J) (hd : T.NearFits ord D le_rfl) (hf : T.FixedNear ord D le_rfl)
    (he : Tree.First J (D.eraseAt le_rfl e) e 0 d) (hg : ∀ i, T.Regular i 0 (T.zone i) (D.array e.toList ∘ ord)) :
    Tendsto (T.eval ord (residualValue D e)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) :=
  (core_motion hk ho (legal_erase hl le_rfl e) (hd.erase_motion hl hk ho hA hg)
    (hf.erase_motion hl hk ho hA hg) he).congr' (Eventually.of_forall fun _ => (residual_eq D e _).symm)

theorem recover_motion [Driven drift] (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hA : 0 < A)
    (hl : D.Legal J) (hd : T.NearFits ord D le_rfl) (hf : T.FixedNear ord D le_rfl)
    (hc : D.Cleared J 0) (hb : T.Boundary ord D le_rfl) (hg : ∀ i, T.Regular i 0 (T.zone i) (D.centerValue ∘ ord)) :
    T.ActiveLimit ord (2*(D.eraseAt le_rfl 0).trimCost) D le_rfl := by
  rw [Tree.center_array] at hg
  let E := D.eraseAt le_rfl 0
  have hv := hd.erase_motion hl hk ho hA hg
  have he := legal_erase hl le_rfl 0
  have hz : E.centerValue = 0 := by rw [Tree.center_array]; exact Tree.eraseAt_coeff _
  have hu := (T.match_bands E J ord).active_null he hv (hc.erase le_rfl) hz (hb.erase hl)
    hk ho (hv.passable J) ((hf.erase_motion hl hk ho hA hg).expands he hk ho)
    (Eventually.of_forall fun _ => .rfl)
  rw [zero_add] at hu
  exact hu.center

end Hilbert16.Flags.Layout.Moving
