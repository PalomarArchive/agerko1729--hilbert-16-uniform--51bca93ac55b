module

public import Hilbert16.Flags.Variations.Paired
public import Hilbert16.Flags.Variations.SingleVisits

@[expose] public section

/-! On each individual pair of adjacent samples the
ordinary discrepancy has a positive exponential rate. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
local notation "𝓦" => (height i ∘ u)

def ExponentialGap (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (u v : β → X) (m : Filter β) :=
  ∃ t>0,∃ C,∀ᶠ a in m,L.Balanced bg (v a) ∧ (∀ j,¬L.dep j → (u a).1 j=(v a).1 j) ∧
    ‖(v a).2-(u a).2‖ ≤ Real.exp (C-t*height i (u a))

omit [l.NeBot] in
lemma ExponentialGap.mono {e : Filter β} (h : L.ExponentialGap bg i u v m) (he : e ≤ m) :
    L.ExponentialGap bg i u v e := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩

omit [l.NeBot] in
lemma ExponentialGap.congr {u' v' : β → X} (h : L.ExponentialGap bg i u v m)
    (hu : u =ᶠ[m] u') (hv : v =ᶠ[m] v') : L.ExponentialGap bg i u' v' m := by
  obtain ⟨t,ht,C,hC⟩ := h
  refine ⟨t,ht,C,?_⟩
  filter_upwards [hC,hu,hv] with x hx hu hv
  rwa [← hu,← hv]

omit [l.NeBot] in
theorem ExponentialGap.rate (h : L.ExponentialGap bg i u v m) (hu : Tendsto 𝓦 m atTop) :
    (∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) ∧
      ∃ a>0,Rate m 𝓦 a (fun x => (v x).2-(u x).2) := by
  obtain ⟨t,ht,C,hC⟩ := h
  refine ⟨hC.mono fun _ h => ⟨h.1,h.2.1⟩,t,ht,fun s hs => ?_⟩
  filter_upwards [hC,(hu.const_mul_atTop (sub_pos.mpr hs)).eventually_ge_atTop C] with x hx hu
  exact hx.2.2.trans (Real.exp_le_exp.mpr (by dsimp [comp] at hu ⊢; linarith only [hu]))

variable {U : ℝ} {r : Option ℝ}
def Moving.Linked (T : L.Moving m A B U p r) (bg : Fin (n+1) → Y → ℂ) (Z : ℕ → β × ℂ → X) :=
  ∀ i : Fin (n+1),i ≠ 0 → L.ExponentialGap bg i (Z (i.val+1)) (Z i.val) (T.flank i 0)

def TestPath.FixedSet.Linked (P : TestPath.FixedSet L bg y) := P.OwnPhase ∧ P.T.moving.Linked bg P.inputs

namespace Deck
variable {D : L.Deck m ι} {k : ℕ} (H : D.Data bg y M A B p d k) {s : Filter (β × ℂ)}
    (base : β × ℂ → Point n (ι→ℂ))
include H
omit [l.NeBot] in
lemma Data.gap_pair (hi : i ≠ 0) (hs : ∀ η>0,s ≤ D.overlap bg B i A p η) :
    L.ExponentialGap bg i (D.raw bg i) (D.previous bg base i) s := by
  obtain ⟨η,hη,t,ht,C,hC⟩ := ((TestPath.small_parameters one_pos).and (H.rows.gap i hi)).exists
  rw [previous,ite_eq_right hi]
  refine ⟨t,ht,C,?_⟩
  filter_upwards [hC.filter_mono (hs _ hη.1)] with x hx
  refine ⟨L.joint_balanced _ _ _,fun j hj => ?_,?_⟩
  · exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hj)
  rw [norm_sub_rev];exact hx

variable [m.NeBot] {R q ε : ℝ} {T : L.Roaming m A R U q 0}
    (h : D.At bg ε T) (hR : R ≤ B) (G : D.Bounds bg y A B p U ε d)
include h hR G
lemma Bounds.linked : T.Linked bg (D.route bg ε base) := by
  intro i hi
  obtain ⟨hs,hu,hv,_⟩ := G.actual_pair (i:=i) h hR H base (.inr rfl)
  exact (H.gap_pair base hi hs).congr hu.symm hv.symm

end Deck

namespace Moving
variable {T : L.Moving m A B U p r} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}

omit [Fintype ι] [l.NeBot] in
lemma flank_each {K : β × ℂ → Prop} (h : ∀ᶠ x in T.flank i 0,K x) :
    ∀ᶠ x in m,∀ᶠ z in (T.D x).moving.flank i 0,K (x,z.2) := by
  obtain ⟨δ,hd,hδ⟩ := h
  filter_upwards [T.fixed hδ] with a ha
  exact ⟨δ,hd,(T.D a).moving_far ha⟩

omit [l.NeBot] in
theorem Linked.each (h : T.Linked bg Z) : ∀ᶠ a in m,(T.D a).moving.Linked bg (fun j => restrictAt a (Z j)) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i=0
  · exact .of_forall fun _ h => (h hi).elim
  obtain ⟨t,ht,C,hC⟩ := h i hi
  exact (flank_each hC).mono fun _ he _ => ⟨t,ht,C,he⟩

end Moving

namespace Deck
variable [m.NeBot] {R q ε : ℝ} {D : L.Deck m ι} {k : ℕ} {T : L.Roaming m A R U q 0}
    (h : D.At bg ε T) (hR : R ≤ B) (H : D.Data bg y M A B p d k) (G : D.Bounds bg y A B p U ε d)
    (hU : 2 ≤ U) (base : β × ℂ → Point n (ι→ℂ))
include h hR H G hU
theorem Bounds.linked_packets : ∀ᶠ a in m,∀ v : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a,
    (v.packet H hU base).Linked :=
  (G.linked H base h hR).each.mono fun _ hv v => ⟨v.own H hU base,hv⟩

end Deck
end Hilbert16.Flags.Layout

