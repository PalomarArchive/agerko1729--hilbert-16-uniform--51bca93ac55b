module

public import Hilbert16.Transfer.Matched.Focus

@[expose] public section

/-! Limits of the matched incoming and outgoing rows. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {v : α → Site} {s t d γ C : ℝ}
open Transfer.Sector (half Row)
open Transfer.Sector.Root (Scene)
variable {e : α → Bool} {e₀ : Bool} {q₀ : Option ℂ}

lemma limit_of_error {u v : α → ℂ} {z : ℂ} (h : Tendsto (fun i => ‖u i-v i‖) l (𝓝 0)) (k : Tendsto v l (𝓝 z)) :
    Tendsto u l (𝓝 z) := by
  simpa only [sub_add_cancel,zero_add] using (tendsto_zero_iff_norm_tendsto_zero.mpr h).add k

namespace Focus
variable (B : Focus l v e e₀ q₀ d s)
include B
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J : Set Z} {y : α → Z} {p : Z}

theorem analytic (H : Row J d s) (ho : IsOpen J) (hp : p∈J) (out : Bool) :
    AnalyticAt ℂ (H.cread out e₀ q₀) p := by
  cases out
  · cases q₀ with
    | none => exact H.analytic 0 0 p hp
    | some w =>
      exact (H.hol e₀ 0 (w,p) ⟨(B.fixed w rfl).1,hp⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht := H.column_hol ho 0 (1,p) ⟨mem_ball_zero_iff.mpr (by norm_num),hp⟩
  exact ht.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem mread (D : Escapes l κ v) (ht : ∀ᶠ i in l,Admissible (e i) C (v i) ∧ κ i ≤ 2*‖Q (v i)‖)
    (hs : 0 < s) (hu : s ≤ 1) (H : Row J d s) (ho : IsOpen J) (out : Bool)
    (hw : ∀ᶠ i in l,home (v i) out ∈ (half (e i) d).region) (hp : p∈J) (hy : Tendsto y l (𝓝 p)) :
    Tendsto (fun i => H.mread out (e i) (κ i) 0 (home (v i) out)
      (Scene.coord out s (q (v i)) (Q (v i))) (y i)) l (𝓝 (H.cread out e₀ q₀ p)) := by
  have A := D.approach
  let w := fun i => home (v i) out
  let x := fun i => Scene.coord out s (q (v i)) (Q (v i))
  let f := fun i => H.read (e i) (κ i) (w i) (x i) (y i)
  have hJ := hy.eventually (ho.mem_nhds hp)
  have hh : ∀ᶠ i in l,Transfer.Sector.Envelope s (κ i) (w i) (x i) := ht.mono fun _ h => h.1.envelope hs hu out h.2
  have hf : Tendsto f l (𝓝 (H.cread out e₀ q₀ p)) := by
    cases out
    · exact H.inner_limit hu hw hJ hh A.grows (ht.mono fun _ h => h.1.inner.le) B.slow (B.fn H hw hp hJ hy)
    exact H.collected_limit ho hw hJ hh A.grows (home_grows A.grows ht) tendsto_const_nhds (by norm_num) hy hp
  refine limit_of_error (((A.err H 1).mono ?_).zero one_pos) hf
  filter_upwards [ht,hh,hw,hJ,A.order H] with i ht hh hw hJ hk
  have he : out=true → x i=1 ∧ κ i≤4*‖w i‖ := by
    rintro rfl; exact ⟨rfl,ht.1.home_scale ht.2⟩
  have hd := H.match_read (u:=0) (κ:=κ i) out (by simpa using hh) hw hJ he zero_le_one hk
  rw [sub_zero] at hd
  exact ⟨norm_nonneg _,hd⟩

end Focus
end Hilbert16.Interior.Contour

