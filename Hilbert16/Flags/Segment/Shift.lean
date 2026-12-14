module

public import Hilbert16.Flags.ResponseTransition
public import Hilbert16.Flags.SpanSamples
public import Hilbert16.Flags.ResponseAngular

@[expose] public section

/-! Move only the complex target of a receding sample. The real
interpolation data and all rates are kept exactly fixed. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)

variable (P bg)

def slide : L.TargetFamily k B (Y:=ι → ℂ) where
  anchor := P.anchor ∘ φ
  far := P.far.comp hφ
  place := P.place ∘ φ
  lower := hφ.eventually P.lower
  ord x := P.ord (φ x) + s x • v
  background x j z := if z = P.place (φ x) ∧ z.im ≠ 0 then bg j (P.ord (φ x) + s x • v) else P.background (φ x) j z

def requestSlide (Q : β → Gaussian.Request ι d) (φ : γ → β) (x : γ) :=
  { Q (φ x) with target := (Q (φ x)).target + s x • v }

local notation "W" => P.slide bg hφ v s
local notation "R" => requestSlide v s Q φ

lemma slide_real (x : γ) (j : Fin (n+1)) (t : ℝ) : (W).background x j t = P.background (φ x) j t := by
  simp [slide]

lemma slide_rate (x : γ) (j : Fin (n+1)) (t : ℝ) :
    L.rate ((W).anchor x) ((W).background x) j t = L.rate (P.anchor (φ x)) (P.background (φ x)) j t := by
  refine congrArg (fun g : ℝ → ℝ => deriv g t) (funext fun u => ?_)
  exact congrArg Complex.re (L.path_eq_at (fun j _ => P.slide_real bg hφ v s x j u) j)

variable {P bg}

lemma Reaches.slide {x : γ} {u w : ι → ℂ} (h : P.Reaches bg (φ x) u w)
    (hs : (P.place (φ x)).im = 0 → s x • v = 0) : (W).Reaches bg x u w := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · by_cases hz : (P.place (φ x)).im = 0
    · simpa [TargetFamily.slide,hz,hs hz] using h.target j hj
    simp [TargetFamily.slide,hz]
  · rw [P.slide_real];exact h.center j hj
  rw [funext (P.slide_real bg hφ v s x j)];exact h.speed j hj

theorem TargetJets.slide (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hs : ∀ᶠ x in k,‖s x • v‖ ≤ |(P.place (φ x)).im|^(d+3)) :
    (W).TargetJets bg R ∧ Gaussian.Request.Receding R y (C+1) k ∧
      (W).point =ᶠ[k] fun x => L.trialPoint bg v (P.point (φ x)) (s x) := by
  have hreach : ∀ᶠ x in k,(W).Reaches bg x (lift (Q (φ x)).center) (lift ((Q (φ x)).jets 0)) := by
    filter_upwards [hφ.eventually h.reach,hs] with x hx hs
    refine hx.slide hφ v s fun hz => ?_
    rw [hz,abs_zero,zero_pow (by omega)] at hs
    exact norm_le_zero_iff.mp hs
  refine ⟨⟨h.pos,hφ.eventually h.place,?_,hreach⟩,
    ⟨ht.value.comp hφ,ht.jets.comp hφ,ht.height.comp hφ,?_⟩,?_⟩
  · exact (hφ.eventually h.target).mono fun x hx => congrArg (· + s x • v) hx
  · filter_upwards [hφ.eventually ht.accurate,hφ.eventually h.place,hs] with x hx hp hs
    let q := Q (φ x)
    change ‖q.target+s x • v-q.taylor‖ ≤ (C+1)*|q.place.im|^(d+3)
    rw [add_sub_right_comm,add_mul,one_mul]
    rw [← hp] at hs
    exact (norm_add_le _ _).trans (add_le_add hx hs)
  filter_upwards [hreach,hφ.eventually h.reach] with x hx hp
  rw [hx.point,hp.point,L.joint_trial]
  rfl

end Hilbert16.Flags.Layout.TargetFamily
