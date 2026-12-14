module

public import Hilbert16.Flags.Intrinsic.ColumnStep

@[expose] public section

/-! Terminal projection is invariant under small displacements
in the solved directions. Nested projections allow the legal
ordinary domain to shrink at each new equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {P : Profile n ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)

theorem empty_restore (q : ℕ) (u : Point n Y) : Profile.empty.restore L bg q u=u.2 :=
  (Section.empty (L:=L) (bg:=bg) (q:=q) (u:=u)).canonical.eq_of_nhds

theorem empty_ordinary : Profile.empty.ordinary L bg=id := funext fun x => empty_restore 0 (0,x)

lemma OrdinaryReady.fixed (h : P.OrdinaryReady (Complexify.lift y)) :
    ∀ᶠ z in 𝓝 (Complexify.lift y),P.solves 0 (0,z) → P.ordinary L bg z = z := by
  obtain ⟨r,hr,he⟩ := h.unique_radius (L:=L) (bg:=bg)
  filter_upwards [he] with z he hz
  refine (he z (by simpa using hr.le) ⟨?_,(h.same (x:=point L bg (0,z) z) (x':=(0,z)) rfl).mpr hz⟩).symm
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs,sub_self];exact S.zero_mem

namespace Columns
theorem embed_start (L : Layout f l n) (bg : Fin (n+1) → ComplexSpace E → ℂ) (y) :
    (start (n:=n) E).embed L bg y=id := by
  rw [embed,empty_ordinary,id_comp]
  exact funext fun _ => add_sub_cancel _ _

variable (C : Columns P E) (h : P.OrdinaryReady (Complexify.lift y))
include h

include C in
theorem same {β : Type} {m : Filter β} {u v : β→Y}
    (hu : Tendsto u m (𝓝 (Complexify.lift y))) (hv : Tendsto v m (𝓝 (Complexify.lift y)))
    (he : ∀ᶠ x in m,u x-v x ∈ P.offsets) :
    P.ordinary L bg ∘ u =ᶠ[m] P.ordinary L bg ∘ v := by
  have ha := C.onto (L:=L) (bg:=bg) h
  filter_upwards [hu.eventually ha,hv.eventually ha,he] with x hu hv he
  have hh := sub_eq_zero.mp ((map_sub C.prj _ _).symm.trans ((C.ker _).mp he))
  exact hu.symm.trans ((congrArg (C.embed L bg y) hh).trans hv)

theorem embed_left : C.prj ∘ C.embed L bg y =ᶠ[𝓝 (C.prj (Complexify.lift y))] id := by
  have ht := (C.window_analytic y (C.prj (Complexify.lift y))).continuousAt.tendsto
  rw [window_center] at ht
  exact ((C.ordinary_prj (L:=L) (bg:=bg) h).comp_tendsto ht).trans (.of_forall (C.window_left y))

variable (K : Columns P (E × ℝ)) {D : Tree n (ι→ℂ) (n+1)}
  (hg : (P.step (lift K.vertical) D).OrdinaryReady (Complexify.lift y))
local notation "H" => K.step D
include hg
theorem step_project :
    P.ordinary L bg ∘ (H).embed L bg y =ᶠ[𝓝 ((H).prj (Complexify.lift y))] (H).embed L bg y := by
  have ht := ((H).window_analytic y ((H).prj (Complexify.lift y))).continuousAt.tendsto
  rw [window_center] at ht
  have hh := ((H).analytic (L:=L) (bg:=bg) hg).continuousAt.tendsto
  rw [center _ hg] at hh
  filter_upwards [ht.eventually (hg.near (L:=L) (bg:=bg)),hh.eventually (h.fixed (L:=L) (bg:=bg))] with u hu hv
  exact hv ((h.same (x:=(0,(H).embed L bg y u)) (x':=point L bg (0,(H).window y u) ((H).embed L bg y u)) rfl).mpr hu.2.1)

theorem step_domain {O : Set (ComplexSpace (E × ℝ))} (ho : O ∈ 𝓝 (K.prj (Complexify.lift y))) :
    ∃ J ∈ 𝓝 ((H).prj (Complexify.lift y)),(H).embed L bg y '' J ⊆ K.embed L bg y '' O := by
  have ht := ((H).analytic (L:=L) (bg:=bg) hg).continuousAt.tendsto
  rw [center _ hg] at ht
  refine ⟨_,?_,image_preimage_subset ..⟩
  filter_upwards [ht.eventually (K.domain h ho),K.step_project (L:=L) (bg:=bg) h hg] with w hw he
  change _ ∈ K.embed L bg y '' O
  rw [← he];exact hw

end Columns
end Hilbert16.Flags.Layout.Profile
