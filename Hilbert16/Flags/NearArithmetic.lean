module

public import Hilbert16.Flags.TrimFits

@[expose] public section

/-! Signed arithmetic on sufficiently narrow collars. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift} {ord : β × ℂ → Y}
  {D E : Tree n Y q} {h : q ≤ n+1} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

namespace Moving
variable [m.NeBot] {hq : q+1 ≤ n+1}

theorem NearFits.sum {I : Type*} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.NearFits ord (D i) h) :
    T.NearFits ord (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).2.1 t),fun d => ?_⟩
    · rw [Tree.sum_root,T.eval_sum]
      exact NearRow.sum fun i hi => (hf i hi).1
    rw [T.sideError_sum h d _ hl]
    exact Expansion.Estimate.sum fun i hi => (hf i hi).2.2 d

def NearCut (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) :=
  Support.Transitions (T.narrow (top h) 0) (T.re (top h)) (T.eval ord D.root) D.support (T.piece ord (top h) D)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma NearCut.product {D E : Tree n Y (q+1)} (hd : T.NearCut ord D hq) (he : T.NearCut ord E hq) :
    T.NearCut ord (D.product E) hq := by
  have hv := (T.narrow_large (top hq) 0).eventually_ge_atTop 0
  intro d
  change Expansion.Estimate _ _ (T.sideError ord (D.product E) hq d) _
  rw [sideError,T.product_partial,Tree.product_root]
  exact Support.Transitions.product hd he (Support.Transitions.orders hd hv) (Support.Transitions.orders he hv) hv d

theorem NearFits.product (hd : T.NearFits ord D h) (he : T.NearFits ord E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.NearFits ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.1.mul he.1,fun t => ?_,NearCut.product hd.2.2 he.2.2⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2.1 _) (he.2.1 _) (hv.unroll.2 _) (hw.unroll.2 _))

theorem NearFits.plus (hd : T.NearFits ord D h) (he : T.NearFits ord E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.NearFits ord (D.plus E) h := by
  unfold Tree.plus
  apply sum (J := J) <;> intro t _ <;> cases t <;> assumption

end Moving

variable {bg : Fin (n+1) → Y → ℂ}

lemma NearTree.restrict (hD : L.NearTree bg J D h) {K : Set Y} (hk : K ⊆ J) : L.NearTree bg K D h := by
  obtain ⟨d,hd⟩ := hD.fits
  refine ⟨hD.legal.restrict hk,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord W hi
  exact ha T (hi.mono hk)

theorem NearTree.product (hd : L.NearTree bg J D h) (he : L.NearTree bg J E h) : L.NearTree bg J (D.product E) h := by
  obtain ⟨k,hk⟩ := hd.fits
  obtain ⟨d,hd'⟩ := he.fits
  refine ⟨hd.legal.product he.legal,max k d,?_⟩
  filter_upwards [hk,hd'] with A hk hh β m _ B U p T ord K hi
  exact (hk.later (le_max_left k d) T hi).product (hh.later (le_max_right k d) T hi) hd.legal he.legal

theorem NearTree.plus (hd : L.NearTree bg J D h) (he : L.NearTree bg J E h) : L.NearTree bg J (D.plus E) h := by
  obtain ⟨k,hk⟩ := hd.fits
  obtain ⟨d,hd'⟩ := he.fits
  refine ⟨Tree.legal_sum _ (by intro i _; cases i <;> first | exact hd.legal | exact he.legal),max k d,?_⟩
  filter_upwards [hk,hd'] with A hk hh β m _ B U p T ord K hi
  exact (hk.later (le_max_left k d) T hi).plus (hh.later (le_max_right k d) T hi) hd.legal he.legal

lemma NearTree.eraseAt (hd : L.NearTree bg J D h) (e : Exponent q) : L.NearTree bg J (D.eraseAt h e) h :=
  hd.plus (certified_atom _ _ (fun _ hx => (hd.legal.analytic_array _ _ hx).neg)).near

lemma SideTree.eraseAt (hd : L.SideTree bg J D h) (hl : D.Legal J) (e : Exponent q) :
    L.SideTree bg J (D.eraseAt h e) h := by
  have ha : AnalyticOnNhd ℂ (-(D.array e.toList)) J := fun _ hx => (hl.analytic_array _ _ hx).neg
  exact hd.plus (SideTree.atom _ _ _ _ _ ha.continuousOn) hl (Tree.legal_atom _ _ ha)

end Hilbert16.Flags.Layout
