module

public import Hilbert16.Flags.ChangeFilter
public import Hilbert16.Flags.Development

@[expose] public section

/-! Changing the anchor filter without changing the analytic paths or zones. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
local notation "S" => h.moving T
include h

lemma path_cosine : L.cosine = G.cosine := by unfold Layout.cosine;rw [h.path]
lemma inner : L.innerLevel = G.innerLevel := by
  unfold Layout.innerLevel Layout.goodLevel Layout.phase
  rw [h.path,h.rate]
lemma good_collar : L.goodCollar = G.goodCollar := by
  unfold Layout.goodCollar;rw [h.path_cosine,h.rate,h.path]
lemma junction_weight : L.junctionWeight = G.junctionWeight := by unfold Layout.junctionWeight;rw [h.realPath,h.rate]
lemma cutoff_weight : L.cutoffWeight = G.cutoffWeight := by unfold Layout.cutoffWeight;rw [h.path]
lemma test_margin : (h.test P).margin = P.margin := by unfold TestPath.margin;rw [h.path_cosine,h.rate]
lemma test_zone : (h.test P).zone i = P.zone i := by rw [TestPath.zone_eq,TestPath.zone_eq,h.level]
lemma test_sector : (h.test P).sector = P.sector := by unfold TestPath.sector;rw [h.sector]

lemma domain_zone : (S).zone = T.zone := funext fun i => funext fun x => h.test_zone (T.D x) i
lemma domain_core : (S).core = T.core := by
  unfold Moving.core TestPath.core
  rw [h.inner];rfl
lemma domain_collar : (S).collar = T.collar := by unfold Moving.collar;rw [h.good_collar];rfl
lemma domain_active : (S).active = T.active := by unfold Moving.active;rw [h.domain_zone,h.domain_core]
lemma domain_points : (S).points = T.points := rfl
lemma domain_narrow : (S).narrow i q = T.narrow i q := by
  ext s
  change (∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ (S).points q ((S).collar i ε)) ↔ _
  rw [h.domain_points,h.domain_collar]
  rfl
lemma domain_flank : (S).flank i q = T.flank i q := by
  ext s
  change (∃ ε>0,∀ᶠ x in (S).points q ((S).zone i),(h.test (T.D x.1)).margin i x.2 < ε → x∈s) ↔ _
  simp only [domain_points,domain_zone,test_margin]
  rfl
lemma path_Z : (S).Z = T.Z := by unfold Moving.Z TestPath.Z;rw [h.path];rfl
lemma path_re : (S).re = T.re := by unfold Moving.re;rw [h.path_Z]
lemma path_point : (S).point ord = T.point ord := by unfold Moving.point;rw [h.path_Z]
lemma moving_delay : (S).delay q = h.moving (T.delay q) := rfl

end Hilbert16.Flags.Layout.SameRule
