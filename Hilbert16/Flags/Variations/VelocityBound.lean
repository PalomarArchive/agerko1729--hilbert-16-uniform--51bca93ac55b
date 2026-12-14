module

public import Hilbert16.Flags.Variations.VelocityBasis
public import Hilbert16.Flags.Variations.VelocityRecord

@[expose] public section

/-! Clean numerator and denominator data give uniform speed
bounds on all sufficiently late tests. These bounds are
available before differentiating on the new tests. -/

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

open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {x : Point n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R H : L.Register bg y} {J K : Set (ι→ℂ)}
local notation "𝕖" => (fun k => (Pi.single k (1:ℂ) : Y))

local notation "δs" => (𝓝[>] (0:ℝ))
variable {g : β → L.Register bg y} {a b c : ℝ}

def BoundsSpeed (P : Profile n ι) (R : L.Register bg y) (b : ℝ) :=
  ∀ i,∀ ξ ∈ R.active i,∀ᶠ δ in δs,∀ᶠ x in ξ.region δ,∀ v,‖P.speed L bg i v (ξ.point x)‖ ≤ b*‖v‖

def BoundsSlope (P : Profile n ι) (R : L.Register bg y) (D : Tree n Y (n+1)) (b : ℝ) :=
  ∀ i,∀ ξ ∈ R.active i,∀ᶠ δ in δs,∀ᶠ x in ξ.region δ,∀ v,‖P.slope L bg v D i (ξ.point x)‖ ≤ b*‖v‖

def BoundsInverse (P : Profile n ι) (R : L.Register bg y) (v : Y) (D : Tree n Y (n+1)) (c : ℝ) :=
  ∀ i,∀ ξ ∈ R.active i,∀ᶠ δ in δs,∀ᶠ x in ξ.region δ,‖(P.slope L bg v D i (ξ.point x))⁻¹‖ ≤ c

theorem BoundsSpeed.limited (h : P.BoundsSpeed R b) (hb : 0 ≤ b) (v : Y) : P.Limited R v :=
  ⟨b*‖v‖,mul_nonneg hb (norm_nonneg v),fun i ξ hs => (h i ξ hs).mono fun _ hd => hd.mono fun _ h => h v⟩

theorem BoundsSpeed.step (ha : P.BoundsSpeed R a) (hb : P.BoundsSlope R D b)
    (hc : P.BoundsInverse R v D c) (hb' : 0 ≤ b) (hc' : 0 ≤ c) :
    (P.step v D).BoundsSpeed R (a+b*c*a*‖v‖) := by
  intro i ξ hs
  filter_upwards [ha i ξ hs,hb i ξ hs,hc i ξ hs] with δ ha hb hc
  filter_upwards [ha,hb,hc] with x ha hb hc w
  rw [speed_step]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_mul]
  calc
    _ ≤ a*‖w‖+(b*‖w‖*c)*(a*‖v‖) := add_le_add (ha w)
      (mul_le_mul (mul_le_mul (hb w) hc (norm_nonneg _) (by positivity)) (ha v) (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem Entry.bounds_inverse (h : P.Entry R J v D) (ht : Tightens R J m g) :
    ∃ c ≥ (0:ℝ),∀ᶠ x in m,P.BoundsInverse (g x) v D c := by
  obtain ⟨W⟩ := DiscEstimate.window h.value
  refine ⟨(‖h.slope.centerValue (lift y)‖/2)⁻¹,by positivity,?_⟩
  filter_upwards [ht.2 h.slope h.valid h.positive _ (safe_mem W)] with x hW i ξ hs
  have hh := inside_test hW hs
  rw [h.slopes] at hh
  exact hh.mono fun _ hd => (safe_bounded hd).2

theorem Numerators.bounds_slope (h : P.Numerators R J D) (ht : Tightens R J m g) :
    ∃ b ≥ (0:ℝ),∀ᶠ x in m,P.BoundsSlope (g x) D b := by
  choose U hu hc he using h
  let a := fun j => (U j).centerValue (lift y)
  let b := ‖a‖+1
  have hb : 0 ≤ b := by dsimp only [b];positivity
  have ha (j : ι) : {z : ℂ | ‖z‖ < b} ∈ 𝓝 (a j) :=
    continuous_norm.continuousAt.tendsto.eventually_lt_const ((norm_le_pi_norm a j).trans_lt (lt_add_one _))
  have hu' (j : ι) := ht.2 (U j) (hu j) (hc j) _ (ha j)
  refine ⟨Fintype.card ι * b,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hu'] with x hx i ξ hs
  filter_upwards [eventually_all.mpr (fun j => inside_test (hx j) hs)] with δ hδ
  filter_upwards [eventually_all.mpr hδ] with x hx v
  refine slope_bound (fun j => ?_) v
  rw [← he j i]
  exact (hx j).le

end Profile
end Hilbert16.Flags.Layout
