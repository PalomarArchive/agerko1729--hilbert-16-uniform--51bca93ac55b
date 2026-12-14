module

public import Hilbert16.Flags.SideMap
public import Hilbert16.Flags.FlankAnnulus

@[expose] public section

/-! Integrating a joint family against a bounded functional
preserves all orders of the moving-side transitions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X] {S : Set X} {J K : Set Y}
  {bg : Fin (n+1) → Y → ℂ} {D : Tree n (Y × X) q} {h : q ≤ n+1}

namespace Moving
lemma flank_packaged [m.NeBot] (T : L.Moving m A B U p) {ord : β × ℂ → Y} {h : q+1 ≤ n+1}
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).JointRows (pairOrd ord) D ((Nat.le_succ _).trans h)) :
    ∀ᶠ x in T.flank (top h) 0, ∀ t : S, T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    filter_upwards [(ho.higher (Fin.zero_le _)).mem.filter_mono (T.flank_le _ _)] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H => exact (T.packaged_joint hv.1).filter_mono ((T.flank_rim_all (top h) 0).trans (T.rim_annulus _ _))
end Moving

variable [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)

theorem SideTree.average (hl : D.Legal (J ×ˢ S)) (hd : L.SideTree (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h)
    (hv : ∀ᶠ A in atTop, L.JointAll A (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h) :
    L.SideTree bg J (Tree.average M D) h := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun K hk hc => SideFit.make fun d => ?_,fun t => ih t (hl.2 t) (hd.2 t) ?_⟩
    swap
    · filter_upwards [hv] with A hv β m _ B U p T ord W hi
      exact (hv T hi).2 t
    let i := top h
    obtain ⟨C,k,hC⟩ := (hd.1 (K ×ˢ S) (Set.prod_mono hk Subset.rfl) (hc.prod hs)).transition d
    refine ⟨‖M‖+C,k,?_⟩
    filter_upwards [hC,hv] with A hC hv β m _ B U p T ord W hi
    have hw := (hi.mono hk).wide S hs
    have hj := hv _ hw
    have he := hC _ (hi.wide S hs)
    change ∀ᶠ x in (T.wide S).flank i k,
      ‖(T.wide S).eval (Moving.pairOrd ord) (sideTail (top h) (.step V I H) d) x‖ ≤ Real.exp (C-d*(T.wide S).re i x) at he
    rw [Moving.sideTail_eq] at he
    have hr := (T.packaged_joint hj.1).filter_mono (T.flank_annulus i 0)
    have ht := (eventually_all_finset (I.cut d)).mpr fun j _ =>
      T.flank_packaged (h := h) ((hl.2 j).restrict hw.subset) hi.band (hj.2 j)
    change ∀ᶠ x in T.flank i k,
      ‖T.eval ord (sideTail (top h) (Tree.average M (.step V I H)) d) x‖ ≤ Real.exp (‖M‖+C-d*T.re i x)
    rw [Moving.sideTail_eq]
    have hk' := T.flank_later i (Nat.zero_le k)
    filter_upwards [hr.filter_mono hk',ht.filter_mono hk',T.wide_flank S he] with x hr ht hC
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := i) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord i (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact hC _ t.property

end Hilbert16.Flags.Layout
