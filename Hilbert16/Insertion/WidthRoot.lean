module

public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! Every inserted width and every positive ordered monomial
has positive roots with bounded derivatives on the thick charts. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}

def System.Roots (D : System α) (f : Space D.f → ℝ) := ∀ k : ℕ, 0 < k →
  ∃ g : Space D.f → ℝ, (∀ z, 0 < g z ∧ g z ^ k = f z) ∧ ∀ y, Core (D.box.drift ×ˢ 𝓝 y) g

theorem System.weight_roots (D : System α) {a : Exponent (D.n+1)} (ha : 0 < a) : D.Roots (D.W.monomial a) :=
  fun k hk => ⟨D.W.monomial (Scales.fraction a k),fun z => ⟨D.W.pos _ z,fraction_power D.W a hk z⟩,
    D.thick_weight (Scales.fraction_pos ha hk).le⟩

theorem System.exponential_roots (D : System α) {f : Space D.f → ℝ} (hf : f ∈ D.W.forms)
    (ha : ∀ z, AnalyticAt ℝ f z) (ht : Tendsto (f ∘ D.box.atHit) atTop atTop) :
    D.Roots (Real.exp ∘ (-f)) := by
  intro k hk
  let r := (k:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let g := r • f
  refine ⟨Real.exp ∘ (-g),fun z => ⟨Real.exp_pos _,?_⟩,fun y => ?_⟩
  · change Real.exp (-(r * f z)) ^ k = Real.exp (-f z)
    rw [← Real.exp_nat_mul]
    congr 1
    unfold r; field_simp
  exact D.thick_damped (D.W.forms.smul_mem _ hf) (fun z => (ha z).const_smul) y
    ((D.thick_grows hf ht y).const_mul_atTop hr)

theorem Slots.roots (P : Slots D E) {f} (hf : D.Roots f) : E.Roots (f ∘ P.old) := by
  intro k hk
  obtain ⟨g,he,hg⟩ := hf k hk
  refine ⟨g ∘ P.old,fun z => he _,fun y => ?_⟩
  have ht := (continuous_fst.tendsto _).comp (P.split.continuous.tendsto y)
  exact Core.pre P.old (hg _) ((P.drifts.comp tendsto_fst).prodMk (ht.comp tendsto_snd))

theorem SlotTower.roots (s : SlotTower S U) : ∀ f ∈ U, E.Roots f := by
  induction s with
  | empty => exact fun _ h => h.elim
  | @one α D B G L P =>
    rintro _ rfl
    exact P.E.exponential_roots P.T.log_form (P.T.add.log_spec P.E.M.valid).1
      ((P.T.grows ((time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits)
  | @append α β γ D E F S T U V _ _ ih ik =>
    rintro _ (⟨u,hu,rfl⟩|hu)
    · exact T.roots (ih _ hu)
    exact ik _ hu

end Hilbert16.Insertion
