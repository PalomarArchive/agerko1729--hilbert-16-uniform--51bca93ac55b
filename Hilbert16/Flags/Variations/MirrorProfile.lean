module

public import Hilbert16.Flags.MirrorLayer
public import Hilbert16.Flags.ProfileGuard
public import Hilbert16.Flags.ProfileCapture

@[expose] public section

/-! Reflection of every equation of the simultaneous profile.
Only the ordinary coordinate needs to be within a fixed ball. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)


def Reflects (P : Profile n ι) (y : ι → ℝ) :=
  P.Each (fun _ d E => star d=d ∧ RealLayers E y)

omit [Fintype ι] in
theorem Reflects.offsets (h : P.Reflects y) {w : Y} (hw : w ∈ P.offsets) : star w ∈ P.offsets := by
  induction P generalizing w with
  | empty => change w=0 at hw;rw [hw,star_zero];rfl
  | step P v D ih =>
    obtain ⟨c,hh⟩ := hw
    refine ⟨star c,?_⟩
    simpa only [star_sub,star_smul,h.2.1] using ih h.1 hh

omit [Fintype ι] in
theorem Reflects.solves (h : P.Reflects y) :
    ∀ᶠ c in 𝓝 (lift y),∀ u (i:Fin (n+1)),P.solves (i.val+1) (mirrorSample (u,c)) ↔ P.solves (i.val+1) (u,c) := by
  induction P with
  | empty => exact .of_forall fun _ _ _ => Iff.rfl
  | step P v D ih =>
    filter_upwards [ih h.1,h.2.2] with c hp hd u i
    simp only [Profile.solves,hp u i,Tree.centralBranch_row,hd u i,map_eq_zero]

omit [Fintype ι] in
theorem mirror_lower (u:X) (j:Fin (n+1)) :
    lowerPoint j (mirrorSample u) = mirrorSample (lowerPoint j u) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases hk : k ≤ j <;> simp [lowerPoint,mirrorSample,hk]

omit [Fintype ι] in
theorem mirror_point {w : X} {c : Y} (hs : ∀ j,L.dep j → bg j (star c) = conj (bg j c)) :
    point L bg (mirrorSample w) (star c) = mirrorSample (point L bg w c) := by
  let v := point L bg w c
  have h : L.Balanced bg (mirrorSample v) := by
    intro j hj
    change conj (v.1 j) = Complex.exp ((∑ k,(L.coeff j k:ℂ)*conj (v.1 k)) + bg j (star c))
    have he : L.Balanced bg v := L.rebuild_balanced _ _
    rw [he _ hj,← Complex.exp_conj,hs _ hj,map_add,map_sum]
    simp only [map_mul,conj_ofReal]
    rfl
  refine (L.rebuild_balanced bg ((mirrorSample w).1,star c)).unique h rfl ?_
  intro j hj
  change L.regenerated bg j _ = conj (L.regenerated bg j _)
  rw [L.regenerated_free bg hj,L.regenerated_free bg hj]
  rfl

omit [Fintype ι] in
theorem Reflects.root (h : P.Reflects y)
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c)) :
    ∀ᶠ c in 𝓝 (lift y),∀ (w:X) (i:Fin (n+1)),
      P.Root L bg (i.val+1) (mirrorSample w) (star c) ↔ P.Root L bg (i.val+1) w c := by
  filter_upwards [hs,h.solves] with c hs hh w i
  have he : P.solves (i.val+1) (mirrorSample (point L bg w c)) ↔ P.solves (i.val+1) (point L bg w c) :=
    hh (point L bg w c).1 i
  rw [Root,Root,mirror_point hs,he]
  change star c-star w.2 ∈ P.offsets ∧ _ ↔ _
  rw [← star_sub]
  have ht : star (c-w.2) ∈ P.offsets ↔ c-w.2 ∈ P.offsets :=
    ⟨fun hu => star_star (c-w.2) ▸ h.offsets hu,fun hu => h.offsets hu⟩
  rw [ht]


local notation "𝓡" => P.restore L bg (i.val+1)

theorem Capture.mirror {w : X} {r : ℝ} (h : P.Capture L bg (i.val+1) w r)
    (hb : ‖𝓡 w - w.2‖ ≤ r)
    (he : ∀ c,‖c-w.2‖ ≤ ‖𝓡 w-w.2‖ →
      (P.Root L bg (i.val+1) (mirrorSample w) (star c) ↔ P.Root L bg (i.val+1) w c)) :
    𝓡 (mirrorSample w) = star (𝓡 w) := by
  apply ((he _ le_rfl).mpr h.here).restore_eq
  intro c hc hf
  change ‖c-star w.2‖ ≤ ‖star (𝓡 w)-star w.2‖ at hc
  have ht : ‖star c-w.2‖ ≤ ‖𝓡 w-w.2‖ := by
    rw [← star_sub,norm_star] at hc
    rw [← norm_star (star c-w.2),star_sub,star_star];exact hc
  have hh := he (star c) ht
  rw [star_star] at hh
  have hu := h.unique.self_of_nhds (star c) (ht.trans hb) (hh.mp hf)
  rw [← hu,star_star]

theorem Reflects.restore (h : P.Reflects y)
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c))
    {w : β → X} (hu : Tendsto (Prod.snd ∘ w) m (𝓝 (lift y)))
    (hv : Tendsto (𝓡 ∘ w) m (𝓝 (lift y)))
    (hr : ∀ᶠ x in m,∃ r,P.Capture L bg (i.val+1) (w x) r ∧ ‖𝓡 (w x)-(w x).2‖ ≤ r) :
    ∀ᶠ x in m,𝓡 (mirrorSample (w x)) = star (𝓡 (w x)) := by
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (h.root hs)
  have ht := ((hv.sub hu).norm).add (hu.dist (tendsto_const_nhds (x:=lift y)))
  simp only [sub_self,norm_zero,dist_self,zero_add] at ht
  filter_upwards [ht.eventually_lt_const hs,hr] with x hx hr
  obtain ⟨r,hr,hr'⟩ := hr
  apply hr.mirror hr'
  intro c hc
  apply hh
  refine (dist_triangle c (w x).2 (lift y)).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_le_add_left hc _).trans_lt hx

end Hilbert16.Flags.Layout.Profile





