module

public import Hilbert16.Flags.Variations.Observed
public import Hilbert16.Flags.Variations.BorderCosts

@[expose] public section

/-! Fixed exponential precision implies every finite order
of angular precision. These orders pass to unions of tests
even when the original rates vary. -/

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
local notation "𝓣" => (fun x => |Complex.im (recoveredPlace (u x))|)

structure Paired (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (u v : β → X) (m : Filter β) : Prop where
  equalFree : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j
  powers : ∀ k : ℕ,∀ᶠ x in m,‖(v x).2-(u x).2‖ ≤ |(recoveredPlace (u x)).im|^k
  close : ∀ j ≤ i,Tendsto (fun x => coord j (v x)-coord j (u x)) m (𝓝 0)

include hc in
theorem Paired.single (h : L.Paired bg i u v m) (hu : L.SingleBorder y bg i side (map u m)) :
    L.SingleBorder y bg i side (map v m) := hu.displaced hc h.powers h.equalFree

omit [l.NeBot] in
theorem Paired.place (h : L.Paired bg i u v m) : recoveredPlace ∘ u =ᶠ[m] recoveredPlace ∘ v :=
  h.equalFree.mono fun _ hx => congrArg (fun z => Complex.log (Complex.log z)) (hx.2 0 L.zero_free)

omit [l.NeBot] in
lemma Paired.pull {γ : Type} {r : Filter γ} {π : γ → β} (h : L.Paired bg i u v m) (he : Tendsto π r m) :
    L.Paired bg i (u ∘ π) (v ∘ π) r :=
  ⟨he.eventually h.equalFree,fun k => he.eventually (h.powers k),fun j hj => (h.close j hj).comp he⟩

include hc
omit [l.NeBot] in
lemma paired_of_growth (hu : Tendsto 𝓦 m atTop) (ht : Rate m 𝓦 0 (fun x => (𝓣 x)⁻¹))
    (hn : ∀ᶠ x in m,(recoveredPlace (u x)).im ≠ 0) (hy : Tendsto (Prod.snd ∘ u) m (𝓝 (lift y)))
    (hg : ∀ j ≤ i,Rate m 𝓦 0 (coord j ∘ u))
    (hu' : ∀ᶠ x in m,L.Balanced bg (u x)) (ha : 0 < a) (hv : Rate m 𝓦 a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) : L.Paired bg i u v m := by
  refine ⟨he,fun k => ?_,?_⟩
  · have h : Rate m 𝓦 a (fun x => ‖(v x).2-(u x).2‖*((𝓣 x)⁻¹)^k) :=
      hv.mul_slow (ht.slow_pow hu _) (.of_forall fun _ => by rw [norm_mul,norm_norm])
    filter_upwards [(h.vanishesAt hu ha).eventually_le_const one_pos,hn] with x hx hn
    rwa [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos (abs_pos.mpr hn) _)] at hx
  suffices hh : ∀ j ≤ i,Rate m 𝓦 a (fun x => coord j (v x)-coord j (u x)) from
    fun j hj => (hh j hj).vanishesAt hu ha
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    by_cases hd : L.dep j
    · let g := fun w : X => (∑ t,(L.coeff j t:ℂ)*w.1 t)+bg j w.2
      have hu₀ : coord j ∘ u =ᶠ[m] fun x => Complex.exp (g (u x)) := hu'.mono fun _ h => h j hd
      have hv₀ : coord j ∘ v =ᶠ[m] fun x => Complex.exp (g (v x)) := he.mono fun _ h => h.1 j hd
      have hb := hv.analytic_move hu ha hy (hc.analytic j hd)
      let F := fun t x => (L.coeff j t:ℂ)*((v x).1 t-(u x).1 t)
      have hh : ∀ t,Rate m 𝓦 a (F t) := by
        intro t
        by_cases hk : L.coeff j t = 0
        · exact .zero (.of_forall fun x => by simp [F,hk])
        have h' := (L.coeff_le_child hk).trans_lt (L.child_lt hd)
        exact (ih _ h' (h'.le.trans hj)).affine_scale hu _
      have hh' : Rate m 𝓦 a (fun x => g (v x)-g (u x)) := by
        refine ((Rate.summed hu Finset.univ (fun j _ => hh j)).add hb hu).congr (.of_forall fun x => ?_)
        simp only [F,g,mul_sub,Finset.sum_sub_distrib];abel
      exact (hh'.exp_move hu ha ((hg _ hj).congr hu₀)).congr (hv₀.sub hu₀).symm
    exact .zero (he.mono fun x h => sub_eq_zero.mpr (h.2 j hd).symm)

theorem FreezeContext.border_paired (hu : Tendsto u m ℬ) (ha : 0 < a)
    (hv : Rate m 𝓦 a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) : L.Paired bg i u v m := by
  have ho := (sample_overlap hc.analytic hc.symm).pull hu
  obtain ⟨ht,hn⟩ := hc.recovered_height i side
  exact paired_of_growth hc (ho.large i le_rfl) (fun _ ha => hu.eventually (ht _ ha))
    (hu.eventually hn) (sample_center.comp hu) ho.slow (hu.eventually sample_balanced) ha hv he

theorem SingleBorder.sweep (hu : L.SingleBorder y bg i side (map u m)) (ha : 0 < a)
    (hv : Rate m 𝓦 a (fun x => (v x).2-(u x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (v x) ∧ ∀ j,¬L.dep j → (u x).1 j=(v x).1 j) :
    L.SingleBorder y bg i side (map v m) ∧ L.Paired bg i u v m := by
  have h := hc.border_paired hu.le ha hv he
  exact ⟨h.single hc hu,h⟩

end Hilbert16.Flags.Layout
