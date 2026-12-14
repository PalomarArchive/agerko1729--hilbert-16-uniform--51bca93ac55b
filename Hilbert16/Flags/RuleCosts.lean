module

public import Hilbert16.Flags.RuleDomains

@[expose] public section

/-! Moving regularity uses only the common path rule. -/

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

lemma cost_back {z : ℂ} {W : ℝ} (ha : (h.test P).Allowed i δ z W) : P.Allowed i δ z W := by
  cases ha with
  | junction r ha hb hc =>
    rw [h.test_sector P] at hb
    rw [h.test_margin P] at hc
    rw [← h.junction_weight]
    exact .junction r ha hb hc
  | cutoff t r s hi ha hd hr hl hs hb hm =>
    rw [h.test_sector P] at ha
    rw [← h.dep] at hd
    rw [← h.child] at hl
    rw [← h.sideFn] at hb
    rw [h.test_margin P] at hm
    rw [← h.cutoff_weight]
    exact .cutoff t r s hi ha hd hr hl hs hb hm

lemma near_row {F : β × ℂ → ℂ} (ht : (S).NearRow i F) : T.NearRow i F := by
  filter_upwards [ht] with δ hδ
  obtain ⟨⟨ha,hb,ε,he,r,hr,hc⟩,ho⟩ := hδ
  unfold Moving.Smooth at ha
  unfold Moving.PoleGrowth at hb
  unfold Moving.Growth at ho
  rw [h.domain_active,h.domain_points] at ha hb hc ho
  rw [h.path_re] at hb
  rw [h.path_Z] at ho
  refine ⟨⟨ha,hb,ε,he,r,hr,?_⟩,ho⟩
  filter_upwards [hc] with x hx
  rcases hx with hx|⟨W,hW,hv⟩
  · exact .inl hx
  exact .inr ⟨W,h.cost_back (T.D x.1) i ε hW,hv⟩

lemma eval_eq (F : Point n Y → ℂ) : (S).eval ord F = T.eval ord F := by
  unfold Moving.eval;rw [h.path_point]

lemma near_fits {D : Tree n Y q} {hq : q ≤ n+1} (ht : (S).NearFits ord D hq) :
    T.NearFits ord D hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨ha,hb,hc⟩ := ht
    have hr := h.near_row T _ ha
    rw [h.eval_eq] at hr
    refine ⟨hr,fun t => ih (hb t),fun d => ?_⟩
    have ht := hc d
    simp only [domain_narrow,path_re,Moving.sideError,Moving.partialSum,eval_eq,path_Z] at ht
    exact ht

end Hilbert16.Flags.Layout.SameRule
