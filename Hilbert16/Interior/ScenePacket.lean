module

public import Hilbert16.Interior.ScenePrice

@[expose] public section

/-!
# Independent analytic coefficients at a regular scalar limit

The gain is separated into an unbounded ordinary amplitude,
a fixed clock power, and an analytic unit. All remaining
fields are analytic in a common bounded array of ordinary
parameters and vanishing profiles.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal

variable {α ι : Type} [Fintype ι] {U : Generic α}
  {g : ScalarAt α} {f : ι → ScalarAt α} {p : ι → ℂ}

structure Packet (U : Generic α) (g : ScalarAt α) (f : ι → ScalarAt α) (p : ι → ℂ) where
  clock : Clock U
  J : Type
  [finite : Fintype J]
  D : Profiles clock J
  amplitude : α → ℝ
  weight : ℚ
  shape : Space (J → ℂ) (Profiles.count J) → ι → ℂ
  unit : Space (J → ℂ) (Profiles.count J) → ℂ
  analytic_shape : AnalyticAt ℝ shape (D.point,0)
  analytic_unit : AnalyticAt ℝ unit (D.point,0)
  anchor : shape (D.point,0) = p
  active : unit (D.point,0) ≠ 0
  positive : ∀ᶠ x in U.tested, 0 < amplitude x.1
  coeff : ∀ᶠ x in U.tested, ∀ i, f i (project x) = shape (D.current x) i
  gain : ∀ᶠ x in U.tested, (clock.offset (project x):ℂ)*g (project x) =
    ↑(amplitude x.1*Real.exp ((weight:ℝ)*clock.log x)) * unit (D.current x)

attribute [instance] Packet.finite

theorem packet (hg : Expr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0)
    (hf : ∀ i, Expr U (f i)) (hl : ∀ i, Tendsto (f i) U.line (𝓝 (p i))) :
    Nonempty (Packet U g f p) := by
  let F := fun j : Option ι => j.elim g f
  have hF : ∀ j, Controlled U (F j) := by rintro (_|j); exact hg.control; exact (hf _).control
  obtain ⟨C,_,S,hS⟩ := Scheme.complete hF (fun _ => 0)
  obtain ⟨v,hv,ht⟩ := S.phase_limit none hn
  let J := Option (S.J ⊕ ι)
  let phase : Term α := ⟨fun a _ => S.phase none a,0⟩
  let t := fun j : J => j.elim phase (Sum.elim S.input (fun i => S.output (some i)))
  let c := fun j : J => j.elim v (Sum.elim S.point (fun i => p i/S.shape S.point (some i)))
  have ha : ∀ j : J, Tendsto (C.value (t j)) U.line (𝓝 (c j)) := by
    rintro (_|i|i)
    · exact ht.congr' (.of_forall fun _ => by simp [t,phase,Clock.value,Term.eval])
    · exact S.converges i
    exact S.output_limit (i := some i) (hl i)
  have hb : ∀ j : J, (t j).weight ≠ 0 → c j = 0 := by
    rintro (_|i|i) he
    · exact (he rfl).elim
    · exact hS.1 i he
    exact hS.2 (some i) he _ (ha (some (.inr i)))
  let D : Profiles C J := ⟨t,c,ha,hb⟩
  let E := Space (J → ℂ) (Profiles.count J)
  let pick := fun (x : E) (i : S.J) => Profiles.join x (some (.inl i))
  have hp : pick (c,0) = S.point := by ext; simp [pick,Profiles.join_zero,c]
  let sh := fun (x : E) i => Profiles.join x (some (.inr i))*S.shape (pick x) (some i)
  let u := fun (x : E) => (sign C.direction:ℂ)*Profiles.join x none*S.shape (pick x) none
  have hj := analyticAt_pi_iff.mp (Profiles.analytic_join (c,0))
  have hk : AnalyticAt ℝ pick (c,0) := AnalyticAt.pi fun i => hj _
  have hL := analyticAt_pi_iff.mp (S.analytic.comp_of_eq hk hp)
  have hs := D.current_join
  have hu : ∀ᶠ x in U.tested, pick (D.current x) = S.args (project x) :=
    hs.mono fun _ h => funext fun i => h (some (.inl i))
  refine ⟨⟨C,J,D,S.amount none,(S.output none).weight+1,sh,u,
    AnalyticAt.pi (fun i => (hj _).mul (hL _)),(analyticAt_const.mul (hj none)).mul (hL none),
    ?_,?_,U.from_base.eventually (S.amount_pos none hn),?_,?_⟩⟩
  · change sh (c,0) = p
    funext i
    simp only [sh,Profiles.join_zero,hp]
    exact div_mul_cancel₀ _ (S.margin (some i))
  · change u (c,0) ≠ 0
    simp only [u,Profiles.join_zero,hp]
    have hn' : sign C.direction ≠ 0 := by unfold sign; split <;> norm_num
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn') hv) (S.margin none)
  · filter_upwards [hs,hu,U.from_base.eventually S.formula] with x h₁ h₂ he i
    simp only [sh,h₁,h₂]
    exact he (some i)
  filter_upwards [hs,hu,S.gain_formula none hn] with x h₁ h₂ he
  have hc : C.value (D.term none) (project x) = S.phase none x.1 := by
    simp [D,t,phase,Clock.value,Term.eval,project]
  simp only [u,h₁,h₂,Rat.cast_add,Rat.cast_one,hc]
  exact he

end Hilbert16.Interior.Scene

