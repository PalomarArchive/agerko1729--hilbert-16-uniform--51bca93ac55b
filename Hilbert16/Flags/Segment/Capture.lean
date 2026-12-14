module

public import Hilbert16.Flags.Segment.Tween
public import Hilbert16.Flags.Segment.Covers

@[expose] public section

/-! Short transverse segments are still sampled by the original
transition filters. On the sides use one additional buffer unit. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable {q : Filter (β × ℂ)} {v : ι → ℂ} {side : Bool} {a : ℝ}
local notation "W" => P.lens bg v d
local notation "U" => (height i ∘ P.point ∘ Prod.fst)

def wall (P : L.TargetFamily m B (Y:=ι → ℂ)) (i : Fin (n+1)) (p A : ℝ) (x : β) :=
  L.sideFn (P.anchor x) (P.background x) i A p (P.place x)

omit [Fintype ι] in
lemma wall_eq (x : β) : P.wall i p A x =
    (P.point x).1 i - (A:ℂ) * ∑ j ∈ Finset.Iio i,(P.point x).1 j - correction p (P.path i x) := rfl

lemma ShortMove.wall_limit (h : P.ShortMove bg v d p i side q) (A : ℝ) :
    Tendsto (fun x => (W).wall i p A x - P.wall i p A x.1) q (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.Iio i) fun j hj => h.gap j (Finset.mem_Iio.mp hj).le
  have hh := ((h.gap i le_rfl).sub (ht.const_mul (A:ℂ))).sub h.buffer
  simp only [Finset.sum_const_zero,mul_zero,sub_zero] at hh
  refine hh.congr' (.of_forall fun x => ?_)
  dsimp only
  rw [wall_eq,wall_eq,Finset.sum_sub_distrib];ring

lemma ShortMove.positive (h : P.ShortMove bg v d p i true q) (A : ℝ) :
    ∀ᶠ x in q,0 ≤ ((W).wall i p A x).re := by
  by_cases hi : i = 0
  · subst i
    filter_upwards [h.base.eventually (P.rim_zone 0 p A)] with x hx
    have he : (W).path 0 x = P.path 0 x.1 := L.free_path_independent _ _ _ _ (fun h => (Fin.zero_le _).not_gt (L.child_lt h))
    have h' : 0 ≤ (P.wall 0 p A x.1).re := hx.2
    have ht : ((W).point x).1 0 = (P.point x.1).1 0 := congrArg Complex.exp he
    have hem : Finset.Iio (0:Fin (n+1)) = ∅ := by ext k; simp
    rw [wall_eq,ht,he,hem,Finset.sum_empty]
    rwa [wall_eq,hem,Finset.sum_empty] at h'
  have he := (h.wall_limit A).norm
  rw [norm_zero] at he
  have hb := (eventually_all_finset (Finset.Iio i)).mpr fun j hj => (h.large _ (Finset.mem_Iio.mp hj).le).eventually_ge_atTop 1
  filter_upwards [h.base.eventually (P.rim_zone i p (A+1)),hb,he.eventually_le_const one_pos] with x hx hb he
  have h₀ : (0:Fin (n+1)) ∈ Finset.Iio i := Finset.mem_Iio.mpr (Fin.pos_iff_ne_zero.mpr hi)
  have hs : 1 ≤ (∑ j ∈ Finset.Iio i,(P.point x.1).1 j).re := by
    rw [Complex.re_sum]
    exact (hb _ h₀).trans (Finset.single_le_sum (fun j hj => zero_le_one.trans (hb j hj)) h₀)
  have hh : P.wall i p A x.1 = P.wall i p (A+1) x.1 + ∑ j ∈ Finset.Iio i,(P.point x.1).1 j := by
    rw [wall_eq,wall_eq,Complex.ofReal_add,Complex.ofReal_one];ring
  have hv := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans he)
  rw [Complex.sub_re,hh,Complex.add_re] at hv
  have ht : 0 ≤ (P.wall i p (A+1) x.1).re := hx.2
  linarith

theorem ShortMove.captured (h : P.ShortMove bg v d p i side q) : q ≤ (W).border p i side := by
  cases side
  · apply move_joint h.base
    filter_upwards [h.angle] with x ht ε he hx
    obtain ⟨hu,hm⟩ := ht hx.2.1
    have hb : |((W).place x).im| * (W).speed i x ≤ 2 := by rw [lens_rate]; exact hx.1
    rcases split_cuff he hx.2.2.1 hx.2.2.2 hm with he|he
    · exact .inl ⟨hb,hu,he⟩
    exact .inr ⟨hb,hu,he⟩
  refine move_rim h.base (fun A => ?_) ?_
  · filter_upwards [h.angle,h.positive A,h.base.eventually (P.rim_zone i p A)] with x ht hp hx
    have hb : |((W).place x).im| * (W).speed i x ≤ 2 := by rw [lens_rate]; exact hx.1.2.1
    exact ⟨⟨hx.1.1,hb,(ht hx.1.2.2).1⟩,hp⟩
  filter_upwards [h.angle,h.base.eventually (P.rim_zone i p 0)] with x ht hx using (ht hx.1.2.2).2

end Hilbert16.Flags.Layout.TargetFamily
