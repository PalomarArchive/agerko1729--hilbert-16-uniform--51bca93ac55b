module

public import Hilbert16.Elimination.Box

@[expose] public section

/-!
# Splitting off one ordinary direction

A product of the free filter with the neighbourhood filter in
the remaining ordinary directions serves as the input filter
of the regular inverse.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box

structure Axis (B : Box) where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  e : (E × ℝ) ≃L[ℝ] B.Y
  origin : B.Y

attribute [instance] Axis.group Axis.space Axis.finite

namespace Axis
variable {B : Box} (A : B.Axis) {F : B.Scalar} {g : B.Y → ℝ}

def read (s : A.E × ℝ) := A.origin + A.e s
def coords (y : B.Y) := A.e.symm (y-A.origin)

@[simp] theorem read_coords (y : B.Y) : A.read (A.coords y) = y := by
  simp [read,coords]

def y (i : ℕ) := (A.coords (B.y i)).1
def z (i : ℕ) := (A.coords (B.y i)).2
def b := (A.coords B.b).1
def t := (A.coords B.b).2

theorem lim : Tendsto (A.coords ∘ B.y) atTop (𝓝 (A.coords B.b)) :=
  (A.e.symm.continuous.tendsto _).comp (B.hy.sub_const _)

abbrev rest : Box where
  X := B.X
  Y := A.E
  free := B.free
  x := B.x
  y := A.y
  b := A.b
  hx := B.hx
  hy := (continuous_fst.tendsto _).comp A.lim

theorem z_limit : Tendsto A.z atTop (𝓝 A.t) := (continuous_snd.tendsto _).comp A.lim

theorem dim : A.rest.dim + 1 = B.dim := by
  have h := A.e.toLinearEquiv.finrank_eq
  rwa [Module.finrank_prod,Module.finrank_self] at h

def put (w : (B.X × A.E) × ℝ) := (w.1.1,A.read (w.1.2,w.2))
def field (F : B.Scalar) := F ∘ A.put
def profile (g : B.Y → ℝ) (z : ℝ) := g (A.read (A.b,z))

theorem analytic (w) : AnalyticAt ℝ A.put w := by
  have h₁ : AnalyticAt ℝ (fun w : (B.X × A.E) × ℝ => w.1.1) w := analyticAt_fst.comp analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun w : (B.X × A.E) × ℝ => w.1.2) w := analyticAt_snd.comp analyticAt_fst
  exact h₁.prod (analyticAt_const.add ((A.e.analyticAt _).comp (h₂.prod analyticAt_snd)))

theorem injective : Injective A.put := by
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ he
  have h₁ : x = x' := congrArg Prod.fst he
  have h₂ : A.origin + A.e (y,z) = A.origin + A.e (y',z') := congrArg Prod.snd he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (A.e.injective (add_left_cancel h₂))
  rw [h₁]

theorem put_limit : Tendsto A.put (A.rest.ranges ×ˢ 𝓝 A.t) B.ranges := by
  have h : Tendsto (fun w : (B.X × A.E) × ℝ => (w.1.2,w.2))
      (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 (A.b,A.t)) :=
    (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
  have he : A.read (A.b,A.t) = B.b := A.read_coords _
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have h₂ := (hc.tendsto _).comp h
  rw [he] at h₂
  exact (tendsto_fst.comp tendsto_fst).prodMk h₂

theorem isolated (h : B.Isolated F) :
    ∀ᶠ i in atTop, (A.rest.atHit i,A.z i) ∈ isolatedZeros (A.field F) := by
  filter_upwards [h] with i hi
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  rw [← he] at hi
  exact Continuation.lift_isolated (A.analytic _).continuousAt hi.1
    (Eventually.of_forall fun _ hv => ⟨hv,fun h => A.injective h⟩) hi

theorem axial_vertical (f : B.Y → ℝ) (p : A.E) (t : ℝ) (k : ℕ) :
    axial f k (A.e (0,1)) (A.read (p,t)) = jet (fun z => f (A.read (p,z))) t k := by
  have he (z : ℝ) : A.read (p,t) + z • A.e (0,1) = A.read (p,t+z) := by
    unfold read
    rw [← map_smul,add_assoc,← map_add]
    simp
  unfold axial jet
  simp_rw [he]
  rw [iteratedDeriv_comp_const_add (f := fun z => f (A.read (p,z)))]
  simp

theorem vertical_limit (h : B.Limits F g) (k : ℕ) :
    Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 (jet (A.profile g) A.t k)) := by
  have he : axial g k (A.e (0,1)) B.b = jet (A.profile g) A.t k := by
    rw [← A.read_coords B.b]
    exact A.axial_vertical _ _ _ _
  rw [← he]
  refine ((h.jets k (A.e (0,1))).comp A.put_limit).congr' ?_
  exact Eventually.of_forall fun w => A.axial_vertical (fun y => F (w.1.1,y)) w.1.2 w.2 k

theorem analytic_profile (h : AnalyticAt ℝ g B.b) : AnalyticAt ℝ (A.profile g) A.t := by
  have he : A.read (A.b,A.t) = B.b := A.read_coords _
  have ha : AnalyticAt ℝ (fun t => A.read (A.b,t)) A.t :=
    analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_const.prod analyticAt_id))
  exact h.comp_of_eq ha he

end Axis
end Hilbert16.Elimination.Box
