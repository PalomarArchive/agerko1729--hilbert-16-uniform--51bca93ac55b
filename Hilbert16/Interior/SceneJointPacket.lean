module

public import Hilbert16.Interior.SceneJointPrice

@[expose] public section

/-! # Simultaneous preparation of a double weight and vanishing perturbations -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal

variable {α ι : Type} [Fintype ι] {U : Generic α}
  (C : Clock U) (D : Coordinate U) (g : ScalarAt α) (k : ℤ) (f : ι → ScalarAt α) (w : ι → ℤ)

structure JointPacket where
  clock : Clock U
  nearer : clock.nearer C.center
  J : Type
  [finite : Fintype J]
  A : Array2 α J
  point : J → ℂ
  limit : Tendsto (A.current clock.log D.log) U.tested (𝓝 (point,0))
  amplitude : α → ℝ
  weight : ℚ
  shape : Space (J → ℂ) (Profiles.count J) → ι → ℂ
  unit : Space (J → ℂ) (Profiles.count J) → ℂ
  analytic_shape : AnalyticAt ℝ shape (point,0)
  analytic_unit : AnalyticAt ℝ unit (point,0)
  anchor : shape (point,0) = 0
  active : unit (point,0) ≠ 0
  positive : ∀ᶠ x in U.tested, 0 < amplitude x.1
  coeff : ∀ᶠ x in U.tested, ∀ i, f i (project x)*(D.sample x:ℂ)^w i = shape (A.current clock.log D.log x) i
  gain : ∀ᶠ x in U.tested, (clock.offset (project x):ℂ)*g (project x)*(D.sample x:ℂ)^k =
    ↑(amplitude x.1*Real.exp ((weight:ℝ)*clock.log x+(k:ℝ)*D.log x)) * unit (A.current clock.log D.log x)

attribute [instance] JointPacket.finite

theorem joint_packet (hg : Expr U g) (hn : ∀ᶠ z in U.base, g z ≠ 0)
    (hf : ∀ i, Expr U (f i))
    (hl : ∀ i, Tendsto (fun x => f i (project x)*(D.sample x:ℂ)^w i) U.tested (𝓝 0)) :
    Nonempty (JointPacket C D g k f w) := by
  let F := fun j : Option ι => j.elim g f
  have hF : ∀ j, Controlled U (F j) := by rintro (_|j); exact hg.control; exact (hf _).control
  obtain ⟨T,hT,S,hS⟩ := Scheme.prepare hF C.center
  obtain ⟨v,hv,ht⟩ := S.phase_limit none hn
  obtain ⟨e,he⟩ := D.track.sign D.nonzero
  let J := Option (S.J ⊕ ι)
  let phase : Term α := ⟨fun a _ => S.phase none a,0⟩
  let t := fun j : J => j.elim phase (Sum.elim S.input (fun i => S.output (some i)))
  let b := fun j : J => j.elim 0 (Sum.elim (fun _ => 0) w)
  let c := fun j : J => j.elim v (Sum.elim S.point (fun _ => 0))
  let A := Array2.build T e t b
  have ha := Array2.eval_build D T e t b he
  have hd : ∀ j : J, Tendsto (fun x => A.eval x.1 (T.log x) (D.log x) j) U.tested (𝓝 (c j)) := by
    intro j
    have h₁ : Tendsto (fun x => T.value (t j) (project x)*(D.sample x:ℂ)^b j) U.tested (𝓝 (c j)) := by
      rcases j with _|i|i
      · have h₂ := (Expr.parameter (U := U) (S.phase none)).lim ht
        simpa [c,t,b,phase,Clock.value,Term.eval,project,Function.comp_def] using h₂
      · simpa [c,t,b,Function.comp_def] using (T.expr _).lim (S.converges i)
      exact S.joint_limit D (some i) (w i) (hl i)
    exact h₁.congr' (ha.mono fun _ h => (h j).symm)
  have hz : ∀ j, ¬ (A.a j = 0 ∧ A.b j = 0) → c j = 0 := by
    rintro (_|i|i) h
    · exact (h ⟨rfl,by simp [A,Array2.build,b]⟩).elim
    · exact hS i (fun he => h ⟨he,by simp [A,Array2.build,b]⟩)
    rfl
  let E := Space (J → ℂ) (Profiles.count J)
  let pick := fun (x : E) (i : S.J) => Profiles.join x (some (.inl i))
  have hp : pick (c,0) = S.point := by ext; simp [pick,Profiles.join_zero,c]
  let sh := fun (x : E) i => Profiles.join x (some (.inr i))*S.shape (pick x) (some i)
  let σ := (↑((sign e)^k):ℂ)*sign T.direction
  let u := fun (x : E) => σ*Profiles.join x none*S.shape (pick x) none
  have hj := analyticAt_pi_iff.mp (Profiles.analytic_join (c,0))
  have hk : AnalyticAt ℝ pick (c,0) := AnalyticAt.pi fun i => hj _
  have hL := analyticAt_pi_iff.mp (S.analytic.comp_of_eq hk hp)
  have hs : ∀ᶠ x in U.tested, ∀ i, Profiles.join (A.current T.log D.log x) i =
      T.value (t i) (project x)*(D.sample x:ℂ)^b i := by
    filter_upwards [ha] with x h i
    rw [Array2.recover]; exact h i
  have hu : ∀ᶠ x in U.tested, pick (A.current T.log D.log x) = S.args (project x) := by
    filter_upwards [hs] with x h
    funext i
    simpa [pick,Scheme.args,t,b] using h (some (.inl i))
  refine ⟨⟨T,hT,J,A,c,A.limit hd hz,S.amount none,(S.output none).weight+1,sh,u,
    AnalyticAt.pi (fun i => (hj _).mul (hL _)),(analyticAt_const.mul (hj none)).mul (hL none),
    ?_,?_,U.from_base.eventually (S.amount_pos none hn),?_,?_⟩⟩
  · ext i; simp [sh,Profiles.join_zero,c]
  · have hh : σ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ (sign_ne e)))
      (Complex.ofReal_ne_zero.mpr (sign_ne T.direction))
    simp only [u,Profiles.join_zero,hp]
    exact mul_ne_zero (mul_ne_zero hh hv) (S.margin none)
  · filter_upwards [hs,hu,U.from_base.eventually S.formula] with x h₁ h₂ he i
    have hh : f i (project x) = T.value (S.output (some i)) (project x)*S.shape (S.args (project x)) (some i) :=
      he (some i)
    simp only [sh,h₁,h₂,hh]
    exact mul_right_comm _ _ _
  filter_upwards [hs,hu,S.joint_gain D none k he hn] with x h₁ h₂ he
  have hc : Profiles.join (A.current T.log D.log x) none = S.phase none x.1 := by
    simp [h₁,t,b,phase,Clock.value,Term.eval,project]
  simp only [u,h₂,Rat.cast_add,Rat.cast_one,hc]
  exact he

end Hilbert16.Interior.Scene

