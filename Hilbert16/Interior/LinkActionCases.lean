module

public import Hilbert16.Interior.LinkActionBound
public import Hilbert16.Interior.LinkActionRelative
public import Hilbert16.Interior.LinkLogGate

@[expose] public section

/-! # Reducing the additive transfer tests to diverging relative lengths -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r : ℝ}
    {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ}

theorem Hits.floor (h : Hits C q p b e) (hb : 0 < b) :
    ∀ᶠ w in near C (Point Q n), b/2 ≤ lower (arg C q w) := by
  have hv := h.mono fun _ h => h.2.1
  rcases growth C q lower (hv.mono fun _ h => hb.le.trans h) with ⟨M,hM⟩|T
  · obtain ⟨A⟩ := Links.key C q lower Transfer.RealForm.scalar
      ((hv.and hM).mono fun i hi => by rw [Real.norm_eq_abs,abs_of_pos (hb.trans_le hi.1)]; exact hi.2)
    exact A.limit.eventually_const_le ((half_lt_self hb).trans_le (ge_of_tendsto (limit_hits C q A.limit) hv))
  exact (high C q lower T.some).eventually_ge_atTop _

def Narrow (p : Q) (b r : ℝ) (x : Point Q n) :=
  dist (nearArgs x) (p,0,0) ≤ r ∧ b/2 ≤ lower x ∧ 0 < L x

theorem Hits.narrow (h : Hits C q p b e) (hb : 0 < b) (he : e < r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) : ∀ᶠ w in near C (Point Q n), Narrow p b r (arg C q w) :=
  (h.close he).and ((h.floor hb).and (high C q L T |>.eventually_gt_atTop 0))

theorem Narrow.strict {x : Point Q n} (h : Narrow p b r x) (hb : 0 < b) (hr : r < 1/2) :
    Strict x.1.2.2 :=
  ⟨⟨(half_pos hb).trans_le h.2.1,(sub_pos.mp h.2.2).le,(small_args.mp h.1).2.2.1.trans_lt hr⟩,sub_pos.mp h.2.2⟩

def Ahead (T : Bridge.Clock C (L ∘ q ∘ C.back)) :=
  Logged C (L ∘ q) ∧ Logged C (lower ∘ q) ∧
    (low C q lower ∨ ∃ S : Bridge.Clock C (lower ∘ q ∘ C.back), S.r < T.r ∧ Split C T.r S.r)

def Beyond (F : Additive.Input Q n × Plane → ℝ) (G : ℝ → Point Q n → Prop) (p : Q) :=
  ∃ R > (0:ℝ), ∃ a > (0:ℝ), ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z)
    (q : (Fin N → ℝ) →L[ℝ] Point Q n) {b e r : ℝ}, a ≤ b → e < r → r < R →
    Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
    ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
    ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings

abbrev atom (F : Additive.Input Q n × Plane → ℝ) (D : Domain (Point Q n))
    (h : AnalyticOnNhd ℝ (endpoint F) (closure D.U)) : Bridge.Atom :=
  ⟨Bridge.space _,Bridge.space _,D.U,D.isOpen,endpoint F,h⟩

theorem Hits.divide (h : Hits C q p b e) (hb : 0 < b) (he : e < r) (hr : r < 1/2)
    (hL : Logged C (L ∘ q)) (hw' : Logged C (lower ∘ q))
    (ha : Proxy C (L ∘ q) (lower ∘ q)) (D : Domain (Point Q n))
    (hf : AnalyticOnNhd ℝ (endpoint F) (closure D.U))
    (hh : ∀ᶠ i in atTop, hits C q i ∈ D.U)
    (hs : EqOn (endpoint H ∘ target) (endpoint F) D.U)
    (hy : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H)
    (hk : ∀ _T : Bridge.Clock C (L ∘ q ∘ C.back), Relative C q Y r → Displaced C q (endpoint F))
    (hd : ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
      ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings) (l : List (Point Q n)) :
    Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings := by
  have ht := growth C q lower (h.mono fun _ h => hb.le.trans h.2.1)
  rcases growth C q L (h.mono fun _ h => h.2.2) with hl|T
  · rcases ht with ht|S
    · obtain ⟨M,hM⟩ := h.bounded hb.le hl ht
      exact Bridge.Atom.bounded_channels (a := atom F D hf) q hh hM l
    exact (h.compact_length S.some hl hy).read_on D.isOpen hs hh l
  let T := T.some
  rcases ht with ht|S
  · exact hd T ⟨hL,hw',.inl ht⟩ l
  let S := S.some
  rcases le_or_gt T.r S.r with hw|hw
  · exact (hk T (h.relative he hr S T hw)).read l
  exact hd T ⟨hL,hw',.inr ⟨S,hw,Proxy.split (v:= L ∘ q) (w:= lower ∘ q) T S ha hw⟩⟩ l

end Hilbert16.Interior.Links.Action
