module

public import Hilbert16.Flags.ConstantCenter
public import Hilbert16.Flags.EndpointLimit

@[expose] public section

/-! Model endpoints, smooth rows and released constant coefficients have the same center. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer Generated Exponent
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ} (P : L.Model bg J)

def base := P.g 0 0 0

lemma analytic_base : AnalyticOnNhd ℂ P.base J := P.analytic 0 0 le_rfl 0

variable [l.NeBot]

lemma base_shift : (P.actions 0 0).shift 0 = 0 := by
  simp [actions,rowShift,exponent]
  rfl

lemma base_stationary : (P.coefficient 0 0).Stationary P.base := by
  refine Tree.stationary_generated _ _ 0 (fun p => Fin.eq_zero _) P.base_shift ?_
  funext x
  simp [rowFn,base]

lemma base_parent (k : ℕ) {t : ℝ} (ht : t ∈ (P.coefficient 0 k).support.set) :
    (k:ℝ) * L.coeff P.r (L.child P.r) ≤ t := by
  obtain ⟨⟨u,w⟩,rfl⟩ := ht
  have hd := (P.actions 0 k).level_le (u,w)
  change head (L.rowShift P.r P.c P.γ 0 u k) ≤ _ at hd
  simpa [L.rowShift_head,Fin.eq_zero u] using hd

lemma base_index : (P.locally_finite 0).index 0 = {0} := by
  ext k
  rw [Tree.Local.mem_index,Finset.mem_singleton]
  constructor
  · rintro ⟨t,ht,he⟩
    by_contra hn
    exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (L.coeff_pos P.dep)).not_ge
      ((P.base_parent k ht).trans he)
  rintro rfl
  refine ⟨0,⟨(0,[]),?_⟩,le_rfl⟩
  simp [Generators.level,Generators.index,Generators.front,Generators.advance,P.base_shift]

lemma released_next : ((P.released 0).next 0).Stationary P.base := by
  change (Tree.sum ((P.locally_finite 0).index 0) (fun k => (P.coefficient 0 k).next 0)).Stationary P.base
  rw [P.base_index,Tree.sum_singleton]
  exact P.base_stationary.2.2

theorem clean_released : (P.released 0).Clean := by
  refine ⟨?_,P.released_next.clean⟩
  intro t ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp ht
  exact (mul_nonneg (Nat.cast_nonneg k) (L.coeff_pos P.dep).le).trans (P.base_parent k hk)

variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

omit [l.NeBot] in
lemma endpoint_base (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    Tendsto (T.eval ord P.value - P.base ∘ ord) (T.points 0 (T.zone P.r)) (𝓝 0) := by
  obtain ⟨_,_,_,H,_⟩ := P.passage h hs
  have ho := H.ordinary H.path.upper.le
  have hd := T.action_domain P.c hs.1 hs.2.2.1 ho.bound
  exact One.Approximates.zero_column P.pos H.approximation hd (ho.coeff 0 0 le_rfl)

lemma row_base (h : T.Inputs bg J K ord) (hs : P.Safe A) (i : Fin (n+1)) :
    Tendsto (T.eval ord (P.row i 0) - P.base ∘ ord) (T.points 0 (T.zone (L.child P.r))) (𝓝 0) := by
  obtain ⟨_,_,_,H,_⟩ := P.passage h hs
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have ht : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  let Q := T.action P.c P.r P.ρ (P.a ∘ ord)
  have he := H.release_column (show 0 ≤ 0 from le_rfl) 1
  have hh : T.eval ord (P.row i 0) = One.smooth P.E (T.modulus P.r) Q (P.columns ord) 0 0 := by
    rw [P.row_read]
    funext x
    simp [Moving.bandRow,One.child,One.row,Expansion.weight,Q]
  have hv : (fun x => Gevrey.sum (fun k => One.Cutoff.term Q (P.columns ord 0 0) k x) 1) = P.base ∘ ord := by
    funext x
    simp [Gevrey.sum,One.Cutoff.term,columns,base]
  have hu : Expansion.Decays (T.points 0 (T.zone (L.child P.r))) (T.re (L.child P.r))
      (T.eval ord (P.row i 0) - P.base ∘ ord) := by
    rw [hh,← hv]
    exact ⟨(1:ℕ)*(8/T.M),by positivity,he⟩
  exact hu.tendsto (T.re_large _ _)

end Hilbert16.Flags.Layout.Model
