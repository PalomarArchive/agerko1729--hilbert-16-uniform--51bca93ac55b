module

public import Hilbert16.Insertion.Zero

@[expose] public section

/-! Reattaching the ordinary residuals of suspended stages. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {Y : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

structure Residual (Y : Type) [TopologicalSpace Y] where
  y : ℕ → Y
  b : Y
  hy : Tendsto y atTop (𝓝 b)

namespace Residual
variable (S : Residual Y)

def sub (σ : ℕ → ℕ) (h : StrictMono σ) : Residual Y := ⟨S.y ∘ σ,S.b,S.hy.comp h.tendsto_atTop⟩

abbrev box (B : Box) : Box where
  X := B.X
  Y := B.Y × Y
  free := B.free
  x := B.x
  y := fun i => (B.y i,S.y i)
  b := (B.b,S.b)
  hx := B.hx
  hy := B.hy.prodMk_nhds S.hy

def proj (B : Box) : (S.box B).X × (S.box B).Y →L[ℝ] B.X × B.Y :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem proj_limit (B : Box) (y : (S.box B).Y) :
    Tendsto (S.proj B) ((S.box B).free ×ˢ 𝓝 y) (B.free ×ˢ 𝓝 y.1) :=
  tendsto_fst.prodMk ((continuous_fst.tendsto y).comp tendsto_snd)

theorem slice_limit (B : Box) :
    Tendsto (fun t : ℕ × (S.box B).Y => (t.1,t.2.1)) (S.box B).slices B.slices :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

def scales (D : Chart) : Scales (S.box D.box) D.n where
  Z := fun i => D.W.Z i ∘ S.proj D.box
  grows := fun y i => (D.W.grows _ i).comp (S.proj_limit D.box y)
  separated := fun y i j h => (D.W.separated _ i j h).comp_tendsto (S.proj_limit D.box y)

abbrev chart (D : Chart) : Chart := ⟨S.box D.box,D.n,S.scales D⟩

theorem pull (D : Chart) (a : Flags.Exponent D.n) :
    (S.scales D).monomial a = D.W.monomial a ∘ S.proj D.box := by
  funext q
  simp only [Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,comp_apply,scales]

theorem mono {D : Chart} {u : D.Scalar} (h : D.Monomial u) :
    (S.chart D).Monomial (u ∘ S.proj D.box) := by
  obtain ⟨a,c,hc,ht⟩ := h
  refine ⟨a,c,hc,?_⟩
  change Tendsto ((S.scales D).normalize a _ ∘ _) _ _
  rw [Scales.normalize,S.pull]
  exact ht.comp (S.slice_limit D.box)

variable {B : Box} {L : HitFloor} {D : Chart} (T : Insert B L D)

abbrev dest := S.sub T.σ T.inc
abbrev point := T.old ∘ (S.dest T).proj D.box

def insert : Insert (S.box B) L ((S.dest T).chart D) where
  σ := T.σ
  inc := T.inc
  dim := by
    change Module.finrank ℝ (D.box.Y × Y) ≤ Module.finrank ℝ (B.Y × Y) + 1
    simp only [Module.finrank_prod]
    have := T.dim
    unfold Box.dim at this
    omega
  old := fun z => ((S.point T z).1,(S.point T z).2,z.2.2)
  width := T.width ∘ (S.dest T).proj D.box
  hit := T.hit.mono fun i h => by
    have he := congrArg (fun v => (v.1,v.2,S.y (T.σ i))) h.1
    exact ⟨he,h.2⟩
  cont := by
    filter_upwards [T.cont] with i hi
    let q := ((S.dest T).box D.box).atHit i
    let π := (S.dest T).proj D.box
    have hs : ContinuousAt (S.point T) q := hi.1.comp (f := π) (x := q) π.continuous.continuousAt
    exact ⟨hs.fst.prodMk (hs.snd.prodMk continuousAt_snd.snd),hi.2.comp (f := π) (x := q) π.continuous.continuousAt⟩
  unique := by
    filter_upwards [T.unique] with i hi
    let q := ((S.dest T).box D.box).atHit i
    filter_upwards [(((S.dest T).proj D.box).continuous.tendsto q).eventually hi] with z hz he hw
    have hx := hz (congrArg (S.proj B) he) hw
    have hy := congrArg (fun t => t.2.2) he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
    exact Prod.ext h₁ (Prod.ext h₂ hy)
  fixed := ((S.dest T).slice_limit D.box).eventually T.fixed
  ordinary := (T.ordinary.comp ((S.dest T).slice_limit _)).prodMk_nhds
    ((continuous_snd.tendsto _).comp tendsto_snd)
  mono := (S.dest T).mono T.mono
  pos := ((S.dest T).slice_limit _).eventually T.pos

theorem placeable {u : B.Scalar} (h : Placeable B L u) : Placeable (S.box B) L (u ∘ S.proj B) := by
  obtain ⟨D,T,he⟩ := h
  refine ⟨_,S.insert T,?_⟩
  rcases he with rfl | he
  · exact Or.inl rfl
  exact Or.inr ((S.dest T).mono he)

end Residual
end Hilbert16.Insertion
