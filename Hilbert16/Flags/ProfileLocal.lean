module

public import Hilbert16.Flags.ProfileRoot
public import Hilbert16.Flags.ProfileSplit

@[expose] public section

/-! Independence from the centres used for successive scalar
solves. Recentring on a genuine root replaces any continuous
isolated section by the canonical nearest solution. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}


variable {w : ι→ℂ} {s' : Point n (ι→ℂ) → (ι→ℂ)}

omit [Fintype ι] in
theorem Root.change (h : P.Root L bg q u b) (hw : w-u.2 ∈ P.offsets) : P.Root L bg q (u.1,w) b :=
  ⟨by simpa only [sub_sub_sub_cancel_right] using offset_sub h.1 hw,h.2⟩

omit [Fintype ι] in
theorem Section.congr (h : P.Section L bg q u b s) (he : s' =ᶠ[𝓝 u] s) : P.Section L bg q u b s' := by
  refine ⟨he.eq_of_nhds.trans h.base,h.continuous.congr_of_eventuallyEq he,?_⟩
  filter_upwards [h.graph,continuousAt_fst.tendsto.eventually he] with p hp ht
  rwa [ht]

theorem Section.canonical (h : P.Section L bg q u u.2 s) : P.restore L bg q =ᶠ[𝓝 u] s := by
  obtain ⟨A,hA,B,hB,hg⟩ := mem_nhds_prod_iff.mp h.graph
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hB
  have ha : ∀ᶠ x in 𝓝 u,‖s x-x.2‖+‖x.2-u.2‖ < r := by
    have ht := ((h.continuous.sub continuousAt_snd).norm.add (continuousAt_snd.sub
      (continuousAt_const (y:=u.2))).norm).tendsto
    apply ht.eventually_lt_const
    simpa [h.base] using hr
  filter_upwards [hA,ha,h.near] with x hx ha hz
  refine hz.restore_eq fun z he hh => (hg (a:=(x,z)) ⟨hx,hB ?_⟩).mp hh
  exact (dist_triangle z x.2 u.2).trans_lt (by rw [dist_eq_norm,dist_eq_norm]; linarith)

omit [Fintype ι] in
theorem Section.identical (h : P.Section L bg q u b s)
    (a : β → X) (ha : Tendsto a m (𝓝 u)) (d : β → Y) (hb : Tendsto d m (𝓝 b))
    (hz : ∀ᶠ t in m,P.Root L bg q (a t) (d t)) : d =ᶠ[m] s ∘ a :=
  (((ha.prodMk_nhds hb).eventually h.graph).and hz).mono fun _ ht => ht.1.mp ht.2

omit [Fintype ι] in
theorem Section.move (h : P.Section L bg q u b s) (hw : w-u.2 ∈ P.offsets) :
    P.Section L bg q (u.1,w) b (fun x => s (x.1,x.2-(w-u.2))) := by
  let C := fun x : X => (x.1,x.2-(w-u.2))
  have ht : C (u.1,w) = u := by simp [C]
  have hc : Continuous C := by unfold C;fun_prop
  have hg : Tendsto (fun p : X × Y => (C p.1,p.2)) (𝓝 ((u.1,w),b)) (𝓝 (u,b)) := by
    simpa only [ht,comp_apply] using ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt (x:=((u.1,w),b)) |>.tendsto
  refine ⟨(congrArg s ht).trans h.base,h.continuous.comp_of_eq hc.continuousAt ht,?_⟩
  filter_upwards [hg.eventually h.graph] with p hp
  change P.Root L bg q p.1 p.2 ↔ p.2 = s (C p.1)
  rw [← hp]
  constructor
  · intro hz;apply hz.change
    simpa using offset_sub P.offset_zero hw
  intro hz;apply hz.change
  simpa [C] using hw

theorem Section.recenter (h : P.Section L bg q u b s) : P.Section L bg q (u.1,b) b (P.restore L bg q) := by
  have hu := h.move h.here.1
  exact hu.congr hu.canonical

end Profile
end Hilbert16.Flags.Layout
