module

public import Hilbert16.Flags.DeckView
public import Hilbert16.Flags.DeckZero
public import Hilbert16.Flags.Segment.Restore

@[expose] public section

/-! The weighted cutoff list at a restored input also
controls the corresponding geometric master costs. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

include h in
omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma At.master (ord : β × ℂ → ι→ℂ) : ∀ᶠ x in ℛ,((R ε 0).point x).1 = (T.point ord x).1 := by
  filter_upwards [(T.anchor _ _).eventually h] with x hx
  change (fun j => Complex.exp (L.path (D.a x.1) (b ε 0 x.1) j x.2)) =
    fun j => Complex.exp (L.path (T.a x.1) (T.b x.1) j x.2)
  rw [hx.1,hx.2]

omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma cover_coords {u v w : Point n (ι→ℂ)} (h : L.WeightCover i u v) (he : v.1 = w.1) :
    L.WeightCover i u w := by
  intro j s hj hk hl
  simp only [compensated,← he]
  exact h j s hj hk hl

omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma damped_coords {v w : Point n (ι→ℂ)} {u r : ℝ} (h : L.JetDamped i v r u) (he : v.1 = w.1) :
    L.JetDamped i w r u := by
  cases h with
  | zero => exact .zero
  | cutoff j s hj ho hl hs hw => exact .cutoff j s hj ho hl hs (by rw [compensated,← he];exact hw)

omit [m.NeBot] in
include h hR H G in
theorem Bounds.cover (ord : β × ℂ → ι→ℂ) : ∀ᶠ x in ℛ,L.WeightCover i (g x) (T.point ord x) := by
  have ha := h.master (B:=B) (i:=i) ord
  have hb : ∀ᶠ x in ℛ,L.WeightCover i ((R ε t).point x) ((R ε 0).point x) := by
    by_cases hi : i=0
    · subst i
      have hz := (h.late (i:=0) hR)
      have h₀ := G.jets 0 _ hz (.of_forall fun _ => .inl rfl)
      have h₁ := G.jets 1 _ hz (G.protected (i:=0) h hR)
      refine zero_cover (B:=B) H.analytic h₁.value h₀.value ?_
      filter_upwards [T.here 0 (T.zone 0),ha] with x hx ha
      change 0 ≤ (((D.scene bg B (V ε 1)).point x).1 0).re
      rw [D.zero_point B bg _ (V ε 0),show (D.scene bg B (V ε 0)) = R ε 0 from rfl,ha]
      exact (T.D x.1).nonneg ((T.D x.1).zone_sector _ hx.1)
    have hg := G.gap i hi
    exact ((hg.1.covers hg.2).filter_mono (G.zone h hR)).mono fun _ hh => hh.1
  filter_upwards [ha,hb] with x ha hb
  change L.WeightCover i (D.point bg (V ε t) x) _
  rw [← D.scene_point bg B]
  exact cover_coords hb ha

omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma local_cutoff {x : β × ℂ} {a : ℂ} {r w : ℝ} {j : Fin (n+1)} {ord : β × ℂ → ι→ℂ}
    (hv : ‖a‖ ≤ w) (hd : L.JetDamped j (T.point ord x) r w) (hj : i ≤ j)
    (hx : x.2 ∈ (T.D x.1).zone j) (hm : i < j → ε ≤ (T.D x.1).margin j x.2) :
    T.LocalCost i ε r x a := by
  cases hd with
  | zero => exact Or.inl (norm_le_zero_iff.mp hv)
  | cutoff k s hd ho hl hs hb =>
    refine .inr ⟨compensated k s (T.point ord x),?_,hv.trans hb⟩
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff j k s hj ((T.D x.1).zone_sector _ hx) hd ho hl hs (((T.D x.1).motion _).buffer _ hx) hm

end Deck
end Hilbert16.Flags.Layout


