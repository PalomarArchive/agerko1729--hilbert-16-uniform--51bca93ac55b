module

public import Hilbert16.Elimination.CentreImage
public import Hilbert16.Elimination.Tolerance

@[expose] public section

/-!
# Composition of active coordinate changes (§8.89)

The old free coordinates are kept on the slices of the
new hits. This suffices to compose estimates on such slices.
The new free filter need not map into the old free filter.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

def slices := (atTop : Filter ℕ) ×ˢ 𝓝 B.b

/-- A change with locally unique exact hits that does not
increase the active ordinary dimension. -/
structure Change (B D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  dim : D.dim ≤ B.dim
  map : D.X × D.Y → B.X × B.Y
  hit : ∀ᶠ i in atTop, map (D.atHit i) = B.atHit (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt map (D.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), map q = map (D.atHit i) → q = D.atHit i
  fixed : ∀ᶠ q in D.slices, (map (D.slice q)).1 = B.x (σ q.1)
  ordinary : Tendsto (fun q => (map (D.slice q)).2) D.slices (𝓝 B.b)

def Stable (F : B.Scalar) : Prop := ∃ c : ℝ, c ≠ 0 ∧ Tendsto (F ∘ B.slice) B.slices (𝓝 c)

variable {B} {D E : Box} {F G : B.Scalar}

theorem Stable.mul (h : B.Stable F) (k : B.Stable G) : B.Stable (F*G) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨a*b,mul_ne_zero ha hb,h.mul k⟩

theorem Stable.pow (h : B.Stable F) (k : ℕ) : B.Stable (F^k) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a^k,pow_ne_zero _ ha,h.pow k⟩

theorem Stable.congr (h : B.Stable F) (he : F ∘ B.slice =ᶠ[B.slices] G ∘ B.slice) :
    B.Stable G := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.congr' he⟩

theorem Stable.visible (h : B.Stable F) (L : Floor (atTop : Filter ℕ)) :
    L.Visible (F ∘ B.atHit) := by
  obtain ⟨a,ha,h⟩ := h
  exact Floor.visible_of_limit (h.comp (tendsto_id.prodMk B.hy)) ha

theorem stable_of_limit {c : ℝ} (ht : Tendsto F B.ranges (𝓝 c)) (hc : c ≠ 0) :
    B.Stable F := ⟨c,hc,ht.comp (B.slice_limit B.b)⟩

namespace Change
variable (R : B.Change D)

def inputs (q : ℕ × D.Y) := (R.σ q.1,(R.map (D.slice q)).2)
theorem approach : Tendsto R.inputs D.slices B.slices :=
  (R.inc.tendsto_atTop.comp tendsto_fst).prodMk R.ordinary

theorem onSlice : R.map ∘ D.slice =ᶠ[D.slices] B.slice ∘ R.inputs :=
  R.fixed.mono fun _ h => Prod.ext h rfl

theorem large : Tendsto (R.map ∘ D.slice) D.slices B.ranges :=
  ((B.slice_limit B.b).comp R.approach).congr' R.onSlice.symm

theorem pull (h : B.Stable F) : D.Stable (F ∘ R.map) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,(h.comp R.approach).congr' (R.onSlice.symm.mono fun _ he => congrArg F he)⟩

def subseq (B : Box) (σ : ℕ → ℕ) (hs : StrictMono σ) : Change B (B.sub σ hs) where
  σ := σ
  inc := hs
  dim := le_rfl
  map := id
  hit := Eventually.of_forall fun _ => rfl
  cont := Eventually.of_forall fun _ => continuousAt_id
  unique := Eventually.of_forall fun _ => Eventually.of_forall fun _ h => h
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd

def same (B : Box) : Change B B := subseq B id strictMono_id

def compose (S : D.Change E) : Change B E where
  σ := R.σ ∘ S.σ
  inc := R.inc.comp S.inc
  dim := S.dim.trans R.dim
  map := R.map ∘ S.map
  hit := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.hit,S.hit] with i hi hs
    exact (congrArg R.map hs).trans hi
  cont := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.cont,S.hit,S.cont] with i hi hs hc
    rw [← hs] at hi
    exact hi.comp hc
  unique := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.unique,S.hit,S.cont,S.unique] with i hi hs hc hu
    rw [← hs] at hi
    filter_upwards [hc.eventually hi,hu] with q hq hu he
    exact hu (hq he)
  fixed := by
    filter_upwards [S.approach.eventually R.fixed,S.onSlice] with q hq hs
    exact (congrArg (Prod.fst ∘ R.map) hs).trans hq
  ordinary := (R.ordinary.comp S.approach).congr'
    (S.onSlice.symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)

def lift {G : D.Scalar} (h : D.SameZeros G (F ∘ R.map)) : D.Lift G F B.atHit where
  σ := R.σ
  inc := R.inc
  proj := R.map
  hit := R.hit
  cont := R.cont
  germ := by
    filter_upwards [h,R.unique] with i hi hu
    filter_upwards [hi,hu] with q hq hu
    exact ⟨hq,fun _ => hu⟩

end Change
end Hilbert16.Elimination.Box
