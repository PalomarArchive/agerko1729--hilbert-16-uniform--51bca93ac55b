module

public import Hilbert16.Interior.LinkOrderedLaw
public import Hilbert16.Interior.LinkDProfile

@[expose] public section

/-! # Comparison, slow damping and fast damping on a saturated flag -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n)

theorem origin (G : Unit B.layers) (h : Bridge.listed B.layers) :
    Dual.Origin (profile B) (rateFloor B G) := by
  refine ⟨⟨⟨0,by simp [profile]⟩,⟨1,by simp [profile]⟩,le_rfl,fun _ => zero_le_one⟩,
    fun i => ⟨h i,⟨0,by simp [profile]⟩,(B.layers.positive i).le,fun _ => le_rfl⟩,?_⟩
  intro i hi
  simpa only [Dual.rate,profile,zero_mul,add_zero] using (principal B G zero_lt_one).fast i hi

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m : ℕ} {z : ℕ → Fin m → ℝ} {C : Elimination.Flagged z}
    {q : (Fin m → ℝ) →L[ℝ] Point Q n} (T : Bridge.Clock C (L ∘ q ∘ C.back))
    (S : Bridge.Clock C (W ∘ q ∘ C.back)) {p : Q} {G : Unit B.layers} (H : Joint B G p)

theorem ordered (hb : B.weighted = false) (hg : Bridge.listed B.layers) (hr : S.r < T.r)
    (hs : Split C T.r S.r) {d : ℝ} (he : Hits C q p d) (hd : d < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B H.ε (arg C q u)) : Displaced C q (endpoint B.F) := by
  obtain ⟨K,hk⟩ := he.key
  refine H.ordered K T S hr hs (origin B G hg) (hk.trans_lt hd) ?_
  filter_upwards [h,(high C q L T).eventually_gt_atTop 0] with x hx hl
  exact actual B hb hl.ne' hx

def Rapid (p : Q) :=
  ∃ e > (0:ℝ), ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Elimination.Flagged z)
    (q : (Fin N → ℝ) →L[ℝ] Point Q n)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (S : Bridge.Clock C (W ∘ q ∘ C.back)),
    T.r < S.r → Split C S.r T.r → Hits C q p e →
    (∀ᶠ u in near C (Point Q n), Good B e (arg C q u)) →
    ∀ l, Bridge.Reads C (Bridge.directions (endpoint B.F) l ∘ q ∘ C.back) Bridge.sourceRings

theorem both (hb : B.weighted = false) (hg : Bridge.listed B.layers) (h : AnalyticAt ℝ B.f (p,0,0))
    (hr : Rapid B p) : Both B p := by
  obtain ⟨G⟩ := unit hg
  obtain ⟨H⟩ := joint B G h
  obtain ⟨e,he,hr⟩ := hr
  let d := min e (H.ε/2)
  have hd : d < H.ε := (min_le_right _ _).trans_lt (half_lt_self H.pos)
  refine ⟨d,lt_min he (half_pos H.pos),?_⟩
  intro N z C q hx hy hv hw T S l
  have hh := hy.mono fun _ h => h.mono hd.le
  rcases lt_trichotomy S.r T.r with hk|hk|hk
  · exact (ordered B T S H hb hg hk (Proxy.split T S hv hk) hx hd hh).read l
  · exact (comparable B T S H hb hk hx hd hh).read l
  exact hr C q T S hk (Proxy.split S T hw hk) (hx.mono (min_le_left _ _))
    (hy.mono fun _ h => h.mono (min_le_left _ _)) l

end Hilbert16.Interior.Links.Relax

