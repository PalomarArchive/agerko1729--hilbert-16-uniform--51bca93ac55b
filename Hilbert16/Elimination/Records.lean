module

public import Hilbert16.Elimination.Promoted

@[expose] public section

/-!
# Records returned by visible elimination

The record condition is a parameter. It can include particular
formulas, derivative and inverse bounds, and domain information
needed when an outer call re-expands the returned map. Its
bounds must hold at every floor at which the field is visible.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box

abbrev HitFloor := Floor (atTop : Filter ℕ)

def Chart.values (B : Chart) (F : B.Scalar) := F ∘ B.box.atHit

structure Records where
  holds : ∀ (B D : Chart), B.box.Change D.box → HitFloor → Prop
  sub : ∀ (B : Chart) σ hs L, holds B (B.sub σ hs) (Change.subseq _ σ hs) L
  compose : ∀ B D E R S L, holds B D R L → holds D E S (L.pull R.inc.tendsto_atTop) →
    holds B E (R.compose S) L

namespace Records
variable (K : Records) (B D : Chart)

def Valid (R : B.box.Change D.box) (F : B.Scalar) : Prop :=
  B.Compatible D R ∧ ∀ L : HitFloor, L.Visible (B.values F) → K.holds B D R L

/-- One fixed map with exact hits. The floor used in the call
does not appear in the data. -/
def Returns (F : B.Scalar) : Prop :=
  ∃ D : Chart, ∃ R : B.box.Change D.box, K.Valid B D R F ∧ D.Monomial (F ∘ R.map)

variable {K B D} {E : Chart} {F G : B.Scalar} {R : B.box.Change D.box}

theorem valid_sub (K : Records) (B : Chart) (F : B.Scalar) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    K.Valid B (B.sub σ hs) (Change.subseq _ σ hs) F :=
  ⟨B.compatible_sub σ hs,fun L _ => K.sub B σ hs L⟩

theorem returns_of_unit (hm : B.Monomial F) : K.Returns B F :=
  ⟨B,Change.same B.box,K.valid_sub B F id strictMono_id,hm⟩

/-- A bounded exterior factor transfers visibility to the new
equation. The two maps can then be composed with the indicated
record bounds. -/
theorem Valid.extend {G M : D.Scalar} (h : K.Valid B D R F)
    (hm : D.Monomial M) (hb : ∀ L : HitFloor, L.Moderate (D.values M))
    (he : (M*G) ∘ D.box.slice =ᶠ[D.box.slices] (F ∘ R.map) ∘ D.box.slice)
    (hg : K.Returns D G) : K.Returns B F := by
  obtain ⟨E,S,hs,hu⟩ := hg
  refine ⟨E,R.compose S,⟨h.1.compose hs.1,?_⟩,?_⟩
  · intro L hl
    apply K.compose B D E _ _ L (h.2 L hl)
    apply hs.2
    refine (hl.pull R.inc.tendsto_atTop).factor (hb _) ?_
    filter_upwards [R.hit,(tendsto_id.prodMk D.box.hy).eventually he] with i hi he
    exact (congrArg F hi.symm).trans he.symm
  apply ((hs.1.pull hm).mul hu).congr
  filter_upwards [S.approach.eventually he,S.onSlice] with q he hs
  change M (S.map (E.box.slice q)) * G (S.map (E.box.slice q)) = F (R.map (S.map (E.box.slice q)))
  rw [show S.map (E.box.slice q) = _ from hs]
  exact he

theorem Returns.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ} (h : K.Returns (B.sub σ hs) F) :
    K.Returns B F := by
  obtain ⟨D,R,hr,hm⟩ := h
  let T := Change.subseq B.box σ hs
  exact ⟨D,T.compose R,⟨(B.compatible_sub σ hs).compose hr.1,
    fun L hl => K.compose _ _ _ T R L (K.sub _ _ _ _) (hr.2 _ (hl.pull hs.tendsto_atTop))⟩,hm⟩

theorem monomial_moderate {a : Flags.Exponent B.n} (ha : 0 ≤ a) (L : HitFloor) :
    L.Moderate (B.values (B.W.monomial a)) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Scales.one]; exact Floor.moderate_const 1
  exact Floor.moderate_of_limit ((B.W.small ha _).comp B.box.hits)

theorem Returns.normalize {a : Flags.Exponent B.n} (ha : 0 ≤ a)
    (h : K.Returns B (B.W.normalize a F)) : K.Returns B F := by
  have hv : K.Valid B B (Change.same B.box) F := K.valid_sub B F id strictMono_id
  exact hv.extend ⟨a,B.basic a⟩ (monomial_moderate ha)
    (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne') h

end Records
end Hilbert16.Elimination
