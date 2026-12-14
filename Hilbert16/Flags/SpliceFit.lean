module

public import Hilbert16.Flags.SpliceRegular
public import Hilbert16.Flags.SideTree

@[expose] public section

/-! Side selection preserves the transitions and joint tests
of intermediate rows. Concentration additionally requires
agreement only for the center coefficients. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Expansion

lemma Estimate.choose_side {X : Type*} {l : Filter X} {H : X → ℝ} {f g : X → ℂ} {r : ℝ}
    (h : Estimate l H f r) (k : Estimate l H g r) (σ : X → Bool) :
    Estimate l H (fun x => if σ x then f x else g x) r := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨max C D,?_⟩
  filter_upwards [hC,hD] with x hx hy
  split
  · exact hx.trans (Real.exp_le_exp.mpr (sub_le_sub_right (le_max_left ..) _))
  exact hy.trans (Real.exp_le_exp.mpr (sub_le_sub_right (le_max_right ..) _))

end Hilbert16.Expansion

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p} {Y : Type}
  {ord : β × ℂ → Y} {D E : Tree n Y q} {h : q ≤ n+1} {J K : Set Y}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ}

namespace Moving

theorem Fits.splice [m.NeBot] (hd : T.Fits ord D h) (he : T.Fits ord E h)
    (hl : D.Legal J) (hk : E.Legal J) (hq : q ≤ n) : T.Fits ord (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    have hi : top h < Fin.last n := hq
    refine ⟨hd.unroll.1.switchRow he.unroll.1 hi,fun t => ih (hd.unroll.2.1 t) (he.unroll.2.1 t)
      (hl.unroll.2 t) (hk.unroll.2 t) (by omega),fun d ε hε => ?_⟩
    change Expansion.Estimate _ _ (T.sideError ord (D.splice E) h d) _
    rw [← T.sideTail_eq,sideTail_splice hl hk]
    have hs (F : Tree n Y (q+1)) (hf : T.Fits ord F h) :
        Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
          (T.eval ord (sideTail (top h) F d)) d := by
      rw [T.sideTail_eq]
      exact hf.unroll.2.2 d ε hε
    exact (hs D hd).choose_side (hs E he) T.tag

omit [NormedSpace ℂ Y] in
theorem Concentrates.splice (hd : T.Concentrates ord K D h) (he : T.Concentrates ord K E h)
    (hc : EqOn D.centerValue E.centerValue K) : T.Concentrates ord K (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih hd.2 he.2 hc⟩
    intro k hk y hy ho
    have hu := hd.1 hk y hy ho
    have hv := he.1 hk y hy ho
    rw [← hc hy] at hv
    rw [Tree.splice_center,Tree.splice_root]
    intro S hS
    change ∀ᶠ x in k,T.eval ord (Tree.switchRow D.root E.root) x ∈ S
    filter_upwards [hu.eventually hS,hv.eventually hS] with x hx hy
    change (if T.tag x then T.eval ord D.root x else T.eval ord E.root x) ∈ S
    split <;> assumption

end Moving

theorem Certified.splice (hd : L.Certified bg J D h) (he : L.Certified bg J E h) (hq : q ≤ n) :
    L.Certified bg J (D.splice E) h := by
  refine ⟨hd.legal.splice he.legal,?_⟩
  filter_upwards [hd.fits,he.fits] with A h₁ h₂ β m _ B U p T ord K hi
  exact (h₁ T hi).splice (h₂ T hi) hd.legal he.legal hq

theorem ConcentratesAll.splice (hd : L.ConcentratesAll A bg J D h) (he : L.ConcentratesAll A bg J E h)
    (hc : EqOn D.centerValue E.centerValue J) : L.ConcentratesAll A bg J (D.splice E) h := by
  intro β m _ B U p T ord K hi
  exact (hd T hi).splice (he T hi) (fun _ hx => hc (hi.subset hx))

theorem JointAll.splice [NormedSpace ℝ Y] (hd : L.JointAll A bg J D h) (he : L.JointAll A bg J E h)
    (hq : q ≤ n) : L.JointAll A bg J (D.splice E) h := by
  intro β m _ B U p T ord K hi
  exact (hd T hi).splice (he T hi) hq

theorem SideTree.splice (hd : L.SideTree bg J D h) (he : L.SideTree bg J E h)
    (hl : D.Legal J) (hk : E.Legal J) : L.SideTree bg J (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hK hc => SideFit.make fun r => ?_,fun t => ih (hd.2 t) (he.2 t) (hl.unroll.2 t) (hk.unroll.2 t)⟩
    rw [sideTail_splice hl hk]
    exact ((hd.1 K hK hc).transition r).choose_side ((he.1 K hK hc).transition r) Tree.sign

end Hilbert16.Flags.Layout


