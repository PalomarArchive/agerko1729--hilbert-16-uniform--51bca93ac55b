module

public import Hilbert16.Flags.CutProduct

@[expose] public section

/-! Certification of products on the same ordinary domain and the same tests. -/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y}

namespace Moving
variable {i : Fin (n+1)}

def piece (ord : β × ℂ → Y) (i : Fin (n+1)) (D : Tree n Y (q+1)) (t : ℝ) :=
  Expansion.weight (T.Z i) (-t) * T.eval ord (D.next t).root

lemma product_partial (D E : Tree n Y (q+1)) (d : ℝ) :
    T.partialSum ord i ((D.product E).support.cut d) (D.product E).next =
    ∑ a ∈ D.support.below E.support d, T.piece ord i D a.1 * T.piece ord i E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change Expansion.weight (T.Z i) (-t) * T.eval ord
    (Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root = _
  rw [Tree.sum_root,eval_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← Expansion.weight_mul]
  exact mul_mul_mul_comm _ _ _ _

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {hq : q+1 ≤ n+1} {ε : ℝ}

lemma piece_orders {D : Tree n Y (q+1)} (h : T.Fits ord D hq) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Support.Orders (T.points 0 (T.collar (top hq) ε)) (T.re (top hq)) D.support
      (T.piece ord (top hq) D) := by
  intro t _ a ha
  have hs := T.child_subexp (hq := hq) (h.unroll.2.1 t) (hl.unroll.2 t) hk ho he
  have hh : Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (Expansion.weight (T.Z (top hq)) (-t)) t := Expansion.weight_bound (.of_forall fun _ => le_rfl)
  rw [piece,mul_comm]
  exact hh.mul_subexponential hs ha

theorem fits_product {D E : Tree n Y q} {h : q ≤ n+1} (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hd : D.Legal J) (he : E.Legal J) (hf : T.Fits ord D h) (hg : T.Fits ord E h) :
    T.Fits ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [← (D.product E).step_eta]
    refine ⟨hf.row.mul hg.row,fun t => ?_,fun d ε hε => ?_⟩
    · refine T.fits_sum _ (J := J) (fun a _ => (hd.unroll.2 _).product (he.unroll.2 _))
        (fun a _ => ih (hd.unroll.2 _) (he.unroll.2 _) (hf.unroll.2.1 _) (hg.unroll.2.1 _))
    rw [product_partial,Tree.product_root]
    exact Support.Transitions.product (fun r => hf.unroll.2.2 r ε hε) (fun r => hg.unroll.2.2 r ε hε)
      (T.piece_orders hf hd hk ho hε) (T.piece_orders hg he hk ho hε)
      (((T.re_large _ 0).eventually_ge_atTop 0).filter_mono (T.collar_zone _ 0 hε)) d

end Moving

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {bg : Fin (n+1) → Y → ℂ}
  {D E : Tree n Y q} {h : q ≤ n+1}

theorem Certified.product (hf : L.Certified bg J D h) (hg : L.Certified bg J E h) :
    L.Certified bg J (D.product E) h := by
  refine ⟨hf.legal.product hg.legal,?_⟩
  filter_upwards [hf.fits,hg.fits] with A hd he
  intro β m _ B U p T ord K hK
  exact T.fits_product hK.subset hK.band hf.legal hg.legal (hd T hK) (he T hK)

theorem HoloAll.mul {F G : Point n Y → ℂ} (hf : L.HoloAll A bg J F) (hg : L.HoloAll A bg J G) :
    L.HoloAll A bg J (F*G) := by
  intro β m _ B U p T ord K hK
  filter_upwards [hf T hK,hg T hK] with x hd he
  exact hd.mul he

end Hilbert16.Flags.Layout
