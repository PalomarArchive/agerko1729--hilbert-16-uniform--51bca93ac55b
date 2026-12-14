module

public import Hilbert16.Passage.Charge

@[expose] public section

/-! §6.15 on a fixed forward path. The two direct rates have a common
prefactor, independent of the target and the width of its collar. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)} {G : Expansion.Level}

/-- Data of a single glued level, with its complete defect list. -/
structure Passage (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (G : Expansion.Level) where
  M : ℝ
  K : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  U : ℝ
  ε : ℝ
  J : ℝ
  N : ℕ
  T : ℝ
  along : L.Along a b M A B C U ε N i T
  request : Request M C U ε J K N
  p : ℝ
  hp : p ∈ Icc 2 U
  P : CauchyGreen.Band
  log_eq : P.f = L.path a b (prev i)
  side_eq : P.L = L.sideFn a b (prev i) A p
  bounds : P.Bounds G.G
  sector : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z
  ray : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ G.scale u
  terms : Gluing.Terms ℂ
  defects : L.DefectList a b A B C U ε J i P.W terms
  rate : ℝ
  pos : 0 < rate
  represents : Gluing.Represents terms rate bounds.E

namespace Passage

variable (H : L.Passage a b i G) {z : ℂ} {R : ℝ}

def fixedExponent (M : ℝ) := min 1 (exponent M (1/64) (1/8)) / 2

lemma fixed_pos (M : ℝ) : 0 < fixedExponent M := half_pos (lt_min one_pos (exponent_pos _ _ _))
lemma fixed_one (M : ℝ) : fixedExponent M ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
lemma fixed_le (M : ℝ) : 2 * fixedExponent M ≤ exponent M (1/64) (1/8) := by
  unfold fixedExponent
  linarith [min_le_right 1 (exponent M (1/64) (1/8))]

def multiple (R : ℝ) := H.rate / collarFactor H.K R (1/64) (1/8)
lemma multiple_pos (R : ℝ) : 0 < H.multiple R := div_pos H.pos (collarFactor_pos _ _ _ _)

/-- Bounds transported to the supports in the proxy band. -/
structure Active (H : L.Passage a b i G) (R v : ℝ) : Prop where
  height : H.P.b < v
  forward : -H.B ≤ v
  margin : 32 * H.ε ≤ L.realPath a b (prev i) v
  size : 8 ≤ L.collarSize a b i v
  slope : 100*(H.bounds.C+1) ≤ H.multiple R * L.targetWeight a b i v
  center : 100*(H.bounds.C+1) ≤ Real.exp (exponent H.M (1/64) (1/8)*L.gapAt a b i v)
  gain : 1024 ≤ Real.exp (fixedExponent H.M * L.realPath a b i v)
  left : ∀ w ∈ H.P.W, w.re = H.P.b → (H.P.L w).re ≤ L.collarSize a b i v/8
  costs : ∀ k w, w ∈ H.P.W → w ∈ H.bounds.E.support k → L.collarSize a b i v/8 ≤ (H.P.L w).re →
    ∃ X W B', -B' ≤ v ∧ H.bounds.E.cost k w = H.rate*W ∧
      L.CostBounds a b H.M H.K B' (1/64) (1/8) R H.rate 0 i w X W

theorem active (hR : 0 ≤ R) : ∀ᶠ v in atTop, H.Active R v := by
  obtain ⟨B',_,_,_,_,hd⟩ := H.defects.estimates H.along H.request (by norm_num : (0:ℝ)<1/64)
    (by norm_num : (0:ℝ)<1/8) hR H.pos (le_refl 0)
  obtain ⟨d,hd⟩ := Gluing.eventually_far.mp hd
  let Z := 2*Real.exp (L.realPath a b (prev i) (max d H.P.b))
  have hz (w) (hw : w ∈ H.P.W) (hv : w.re ≤ max d H.P.b) : (H.P.L w).re ≤ Z := by
    rw [H.side_eq]
    exact H.along.side_bounded H.hp (H.sector w hw) hv
  let F := 100*(H.bounds.C+1)
  have h₁ := H.along.target_grows.const_mul_atTop (H.multiple_pos R)
  have h₂ := Real.tendsto_exp_atTop.comp
    (H.along.gap_grows.const_mul_atTop (exponent_pos H.M (1/64) (1/8)))
  have h₃ := Real.tendsto_exp_atTop.comp ((H.along.grows i).const_mul_atTop (fixed_pos H.M))
  filter_upwards [eventually_gt_atTop H.P.b,eventually_ge_atTop (-H.B),eventually_ge_atTop (-B'),
    H.along.collar_grows.eventually_ge_atTop 8,H.along.collar_grows.eventually_gt_atTop (8*Z),
    h₁.eventually_ge_atTop F,h₂.eventually_ge_atTop F,h₃.eventually_ge_atTop 1024,
    (H.along.grows (prev i)).eventually_ge_atTop (32*H.ε)]
    with v hv hv' hb hx hz' h₁ h₂ h₃ hm
  refine ⟨hv,hv',hm,hx,h₁,h₂,h₃,fun w hw he => ?_,fun k w hw hk hs => ?_⟩
  · linarith only [hz w hw (he.trans_le (le_max_right _ _)),hz']
  have hr : d ≤ w.re := le_of_not_gt fun hr => by
    linarith only [hz w hw (hr.le.trans (le_max_left _ _)),hz',hs]
  obtain ⟨t,ht,he,hc⟩ := H.represents.listed k
  obtain ⟨_,X,hX⟩ := hd w hw hr t ht (he ▸ hk)
  exact ⟨X,t.cost w,B',hb,congrFun hc w,hX⟩

lemma upper (z : ℂ) (hz : z ∈ H.P.W) : (H.P.L z).re ≤ L.reScale a b (prev i) z := by
  rw [H.side_eq]
  exact (H.along.strip _ _ (H.sector z hz)).upper _ H.hp

lemma Active.direct {H : L.Passage a b i G} (h : H.Active R z.re)
    (hz : z ∈ H.P.O) (hs : L.collarSize a b i z.re ≤ (H.P.L z).re)
    (hZ : L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re) {y d : ℝ}
    (hy : 100*(H.bounds.C+1) ≤ y) (hd : 16*d ≤ y*(H.P.L z).re)
    (hrate : ∀ w X W B', -B' ≤ z.re → L.CostBounds a b H.M H.K B' (1/64) (1/8) R H.rate 0 i w X W →
      (1/8) * (H.P.L z).re ≤ L.reScale a b (prev i) w → y * L.reScale a b (prev i) w ≤ H.rate*W) :
    Nonempty (G.Direct z d H.bounds.budget) := by
  have hs' := div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 8)
  refine H.bounds.direct_of_rate hz h.height H.ray (h.size.trans hs) ?_ hy hd
    (fun w hw he => (h.left w hw he).trans hs') ?_
  · rw [H.log_eq]
    unfold reScale at hZ
    linarith only [hZ]
  intro k w hw hk he
  obtain ⟨X,W,B',hv,hk,hc⟩ := h.costs k w hw hk (hs'.trans he)
  have hupper := H.upper w hw
  rw [hk]
  exact (mul_le_mul_of_nonneg_left hupper (by linarith [H.bounds.C_nonneg])).trans
    (hrate w X W B' hv hc (by linarith only [he,hupper]))

end Passage
end Hilbert16.Flags.Layout

