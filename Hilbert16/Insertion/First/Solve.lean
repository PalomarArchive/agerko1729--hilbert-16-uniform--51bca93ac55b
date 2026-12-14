module

public import Hilbert16.Insertion.First.Ordinary

@[expose] public section

/-! The outer solve keeps the unsolved inputs linear and the
whole chart of the original rank. Its single new coordinate is
either an ordinary ratio or an inserted independent width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {K : GraphRules} (X : Vertex K) {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)

structure OuterSolve where
  Y : Vertex K
  τ : ℕ → ℕ
  inc : StrictMono τ
  project : Y.points → X.points
  hit : ∀ᶠ i in atTop, project (Y.box.atHit i) = X.box.atHit (τ i)
  goes : Tendsto project Y.box.ranges X.box.ranges
  affine : AffineCore Y.box.ranges project
  dim : rank Y.box = rank X.box
  first : Y.box.X →L[ℝ] X.box.X
  surj : Surjective first
  Extra : Type
  [grp : NormedAddCommGroup Extra]
  [space : NormedSpace ℝ Extra]
  [finite : FiniteDimensional ℝ Extra]
  ordinary : Y.box.Y ≃L[ℝ] A.E × Extra
  unpack : ∀ z, (A.unpack (project z)).1 = (first z.1,(ordinary z.2).1)
  width : Y.box.Scalar
  pos : ∀ z, 0 < width z
  small : Tendsto width Y.box.ranges (𝓝 0)
  roots : BoundedRoots Y.box.ranges width
  joint : JointFactor Y.chart width
  shift : ℝ
  coord : Extra →L[ℝ] ℝ
  value : pivot C ∘ project =ᶠ[Y.box.nearby] fun z => width z * (shift + coord (ordinary z.2).2)
  controls : ∀ {L : HitFloor}, L.Visible (width ∘ Y.box.atHit) →
    Controls L (fderiv ℝ project ∘ Y.box.atHit) (fun _ => ContinuousLinearMap.id ℝ Y.points)
  record : ∀ {L : HitFloor} {S : X.fields}, Calculated X.chart L S (pivot C) →
    (L.pull inc.tendsto_atTop).Visible (width ∘ Y.box.atHit) →
    Program K X L S Y (insert width (pulled S project)) τ project

attribute [instance] OuterSolve.grp OuterSolve.space OuterSolve.finite

namespace OuterSolve
variable {X C} (S : OuterSolve X C)

def ratio (z : S.Y.points) := S.shift + S.coord (S.ordinary z.2).2
abbrev lift := (S.first.prodMap ((ContinuousLinearMap.fst ℝ _ _).comp S.ordinary.toContinuousLinearMap))

def Bounded (a : Exponent X.chart.n) := S.width = X.chart.W.monomial a ∘ S.project ∧
  S.shift = 0 ∧ Bijective S.coord ∧ Bijective S.first

def Escape := S.shift ≠ 0 ∧ S.coord = 0 ∧
  S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |pivot C (X.box.atHit (S.τ i))|

theorem ratio_core : Core S.Y.box.ranges S.ratio := by
  let u := S.coord.comp ((ContinuousLinearMap.snd ℝ _ _).comp S.ordinary.toContinuousLinearMap)
  let v := u.comp (ContinuousLinearMap.snd ℝ S.Y.box.X S.Y.box.Y)
  exact (Core.const _).add (Core.clm v ((u.continuous.tendsto _).comp tendsto_snd))

theorem analytic : ∀ᶠ z in S.Y.box.ranges, AnalyticAt ℝ S.project z := S.affine.analytic

theorem nearby : Tendsto S.project S.Y.box.nearby X.box.nearby :=
  nearby_map S.goes (S.analytic.mono fun _ hz => hz.continuousAt)

theorem divisor {L : HitFloor} (hv : L.Visible (S.width ∘ S.Y.box.atHit)) : Divisor S.Y.chart L S.width :=
  ⟨S.joint,hv,Eventually.of_forall fun z => (S.pos z).ne'⟩

end OuterSolve
end Hilbert16.Insertion
