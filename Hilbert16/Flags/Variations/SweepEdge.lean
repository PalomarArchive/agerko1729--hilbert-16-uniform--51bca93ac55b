module

public import Hilbert16.Flags.ProfileMidLink
public import Hilbert16.Flags.Variations.Simple
public import Hilbert16.Flags.Variations.TwoSections
public import Hilbert16.Flags.Variations.ViewsRefine

@[expose] public section

/-! Moving both ends of a junction in the same ordinary
direction gives the transitions needed for differentiation. -/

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
attribute [local irreducible] sampleBorder

namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {j k : Junction n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R : L.Register bg y} {J : Set (ι→ℂ)}
  {e : Filter (j.ι × ℂ)}
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "V" => (re ∘ j.phase ∘ Prod.fst)
local notation "T" => (P.motion L bg v)

def SweepBound (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (v : Y) (j : Junction n Y) (m : Filter (j.ι × ℂ)) :=
  Tendsto Prod.fst m j.l ∧ ∃ C,∀ᶠ x in m,|height i (P.arc L bg i v (j.before x.1) x.2)-(j.phase x.1).re| ≤ C

lemma SweepBound.large (h : P.SweepBound L bg i v j e) : Tendsto (height i ∘ uncurry 𝒢) e atTop := by
  obtain ⟨hm,C,hC⟩ := h
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hC,(j.large.comp hm).eventually_ge_atTop (b+C)] with x h ht
  change b+C ≤ (j.phase x.1).re at ht
  change b ≤ height i (P.arc L bg i v (j.before x.1) x.2)
  linarith [neg_le_of_abs_le h]

def sweepEdge (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (v : Y) (j : Junction n Y) (m : Filter (j.ι × ℂ))
    (h : P.SweepBound L bg i v j m) : Junction n Y where
  ι := j.ι × ℂ
  l := m
  phase := fun x => coord i (P.arc L bg i v (j.before x.1) x.2)
  large := h.large
  before := fun x => P.arc L bg i v (j.before x.1) x.2
  after := fun x => P.swing L bg i v (j.after x.1) x.2

def Reaches (j : Junction n Y) (m : Filter (j.ι × ℂ)) :=
  ∀ᶠ a in atTop,Tendsto (insertChord 0 (shortStep j.phase a)) (zone j.l) m

omit [Fintype ι] in
theorem Reaches.discs {r : j.ι → ℝ} (hr : ∀ᶠ x in j.l,Real.exp (-C*(j.phase x).re) ≤ r x) :
    Reaches j (Hilbert16.Flags.discs j.l r) :=
  shortStep_reaches (b:=C) j.large (by simpa only [Pi.zero_apply,norm_zero,zero_add] using hr)

omit [Fintype ι] in
lemma Reaches.select (h : Reaches j e) :
    ∀ᶠ a in atTop,Tendsto (fun x => (x,shortStep j.phase a x)) j.l e := by
  filter_upwards [h] with a ha
  have ht : Tendsto (fun x : j.ι => (x,(1:ℝ))) j.l (zone j.l) :=
    fun _ h => (eventually_prod_principal_iff.mp h).mono fun _ hh => hh 1 ⟨zero_le_one,le_rfl⟩
  simpa only [comp_def,insertChord,chord,one_smul,Pi.zero_apply,zero_add] using ha.comp ht

lemma SweepBound.restricted (hb : P.SweepBound L bg i v j e)
    (hl : R.Linked) (hi : i ≠ 0) (he : P.sweepEdge L bg i v j e hb ∈ R.restrictions.edge i.val) :
    ∃ C,∀ᶠ x in e,|height i (uncurry Γ x)-(j.phase x.1).re| ≤ C := by
  have hp := (Register.restricted_match hl he).2 hi
  have ht : Tendsto (fun x => coord i (uncurry Γ x)-coord i (uncurry 𝒢 x)) e (𝓝 0) := hp.close i le_rfl
  obtain ⟨c,h⟩ := hb.2
  refine ⟨1+c,?_⟩
  filter_upwards [h,ht.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx hh
  have ha : |height i (uncurry Γ x)-height i (uncurry 𝒢 x)| ≤ 1 := (abs_re_le_norm _).trans hh
  exact (abs_sub_le _ _ _).trans (add_le_add ha hx)

end Profile
end Hilbert16.Flags.Layout
