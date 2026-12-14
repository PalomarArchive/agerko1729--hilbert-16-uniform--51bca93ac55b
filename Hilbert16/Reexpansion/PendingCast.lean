module

public import Hilbert16.Reexpansion.PendingLeaf

@[expose] public section

/-! Adding a residual without freezing the independent width. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External.Plan
open Elimination Box
variable {B : Box} {A : B.Axis} {L : HitFloor}
variable (T : Plan A.rest L) {K : (B.X × A.E) × ℝ → ℝ}
  (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))

def step : Coarse A L (external T.D T.H) := ⟨K,C,T.R,j,h⟩

abbrev raised : Box where
  X := T.D.X
  Y := T.D.Y × ℝ
  free := T.D.free
  x := T.D.x
  y := fun i => (T.D.y i,(T.step C j h).residual i)
  b := (T.D.b,0)
  hx := T.D.hx
  hy := T.D.hy.prodMk_nhds (T.step C j h).lim

abbrev drop (_T : Plan A.rest L) (z : ℕ × (_T.D.Y × ℝ)) := (z.1,z.2.1)

def projection : (T.D.X × (T.D.Y × ℝ)) →L[ℝ] T.D.X × T.D.Y :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem terminal {g : T.D.Scalar} (hg : Terminal T.D g) :
    Terminal (T.raised C j h) (g ∘ T.projection) := by
  rcases hg with rfl | ⟨U,a,π,rfl,he⟩
  · exact Or.inl rfl
  exact Or.inr ⟨U,a,π.comp T.projection,rfl,he⟩

def heightInput (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) := (T.value (T.drop z) w,w^j*z.2.2)

theorem argument (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) :
    (T.step C j h).point (atWidth (T.raised C j h) z w) = T.heightInput j z w := by
  have he := T.retain (atWidth T.D (T.drop z) w)
  exact Prod.ext rfl (congrArg (fun u => u^j*z.2.2) he)

variable {ι : Type} {l : Filter ι} {q : ι → ℕ × (T.D.Y × ℝ)} {w : ι → ℝ}

theorem input_limit (hq : Tendsto q l (T.raised C j h).slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun i => T.heightInput j (q i) (w i)) l (A.rest.ranges ×ˢ 𝓝 0) := by
  have hs := ((hw.pow j).mul ((T.step C j h).u_limit.comp hq))
  rw [mul_zero] at hs
  exact (T.approach ((T.step C j h).lower.comp hq) hw).prodMk hs

def raise : Plan B L where
  D := T.raised C j h
  H := T.H
  R := (T.step C j h).change
  retain := fun z => T.retain ((T.step C j h).param z)
  fixed := by
    have he : Tendsto (fun p : (ℕ × (T.D.Y × ℝ)) × ℝ => (T.drop p.1,p.2))
        ((T.raised C j h).slices ×ˢ 𝓝 0) (T.D.slices ×ˢ 𝓝 0) :=
      ((T.step C j h).lower.comp tendsto_fst).prodMk tendsto_snd
    exact he.eventually T.fixed
  ordinary := by
    have ht := T.input_limit C j h (l := (T.raised C j h).slices ×ˢ 𝓝 0) tendsto_fst tendsto_snd
    have ha := tendsto_snd.comp (A.put_limit.comp ((tendsto_fst.comp ht).prodMk (C.limit.comp ht)))
    exact ha.congr' (Eventually.of_forall fun p =>
      congrArg (fun z => (A.put (C.restore z)).2) (T.argument C j h p.1 p.2).symm)

theorem raise_value (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) :
    (T.raise C j h).value z w = A.put (C.restore (T.heightInput j z w)) :=
  congrArg (A.put ∘ C.restore) (T.argument C j h z w)

end Hilbert16.Reexpansion.External.Plan
