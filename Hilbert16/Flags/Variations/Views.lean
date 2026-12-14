module

public import Hilbert16.Flags.Variations.LinkedPair
public import Hilbert16.Flags.Variations.BorderCosts
public import Hilbert16.Flags.ProfileControl

@[expose] public section

/-! Active observations at the two ends of an edge remain
available on projected subfamilies, with the original cost
when the heights at the projections are comparable. -/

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

variable {γ : Type} {r : Filter γ} {u : β → Point n (ι→ℂ)} {w : γ → Point n (ι→ℂ)}
  {V : β → ℝ} {k : Fin (n+1)} {j : Junction n (ι→ℂ)} {R : L.Register bg y}
  {T : Profile n ι} {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
local notation "t" => (recoveredPlace ∘ u)
local notation "U" => (height i ∘ u)

omit [l.NeBot] in
lemma samples_recovered (hs : samples L k w (recoveredPlace ∘ w) bg F S r) (h : map u m ≤ map w r) :
    samples L k u t bg F S m := by
  intro N
  obtain ⟨d,hd,a,ha⟩ := hs N
  have hw : ∀ᶠ z in map w r,L.FrozenAt bg k F S N d (jetPrice k z (recoveredPlace z) a) z :=
    eventually_map.mpr ha
  exact ⟨d,hd,a,eventually_map.mp (hw.filter_mono h)⟩

omit [l.NeBot] in
lemma Profile.Guarded.recovered (hs : T.Guarded L bg k w (recoveredPlace ∘ w) r) (h : map u m ≤ map w r) :
    T.Guarded L bg k u t m := by
  refine hs.mono ?_
  rintro P v D ⟨⟨S,hS⟩,a,W,ha⟩
  have hw : ∀ᶠ z in map w r,P.slope L bg v D k z ∈ Profile.safe W := eventually_map.mpr ha
  exact ⟨⟨S,samples_recovered hS h⟩,a,W,eventually_map.mp (hw.filter_mono h)⟩

namespace Register
def Watches (R : L.Register bg y) := (R.observed hc).Fewer R

theorem watches_observed : (R.observed hc).Watches hc :=
  ⟨fun _ _ h => h.elim id Or.inr,fun _ _ h => h⟩

structure Views (R : L.Register bg y) (i k : Fin (n+1)) (u : β → X) (m : Filter β) : Prop where
  adjacent : k=i ∨ k.val+1=i.val
  border : ∃ side,Tendsto u m (L.sampleBorder y bg i side)
  formulas : ∀ F ∈ R.panel.fields (k.val+1),∃ S,samples L k u (recoveredPlace ∘ u) bg F S m
  guarded : ∀ P : Profile n ι,P.Safety R → P.Guarded L bg k u (recoveredPlace ∘ u) m

include hc in
theorem views_border (hk : k=i ∨ k.val+1=i.val) (hk' : k=i ∨ k=prev i)
    (hw : Tendsto w r ℬ) (hs : borderSight hc hk' hw ∈ R.active k) (h : map u m ≤ map w r) :
    R.Views i k u m := by
  refine ⟨hk,⟨side,h.trans hw⟩,?_,?_⟩
  · intro F hF
    obtain ⟨S,hS⟩ := samples_border hc hk' R hw hs hF
    exact ⟨S,samples_recovered hS h⟩
  intro P hP
  obtain ⟨_,hg⟩ := (hP.guarded hs).exists
  exact Profile.Guarded.recovered hg h

variable (hl : R.Linked) (ho : R.Watches hc) (hj : j ∈ R.edge i.val)
include hl ho hj
theorem views_upper (h : map u m ≤ map j.before j.l) : R.Views i i u m := by
  obtain ⟨_,side,hb⟩ := hl _ _ hj
  exact views_border hc (.inl rfl) (.inl rfl) hb.le (ho.1 _ (R.sees_upper hc hj hb)) h

theorem views_lower (hk : k.val+1=i.val) (h : map u m ≤ map j.after j.l) : R.Views i k u m := by
  have hi : i ≠ 0 := by intro h; rw [h] at hk; simp at hk
  have he : k=prev i := by apply Fin.ext; change k.val=i.val-1; omega
  obtain ⟨hp,side,hb⟩ := hl _ _ hj
  have hv := (hp.2 hi).single hc hb
  exact views_border hc (.inr hk) (.inr he) hv.le (ho.1 _ (R.sees_lower hc hj hk he hv)) h

end Register
end Hilbert16.Flags.Layout

