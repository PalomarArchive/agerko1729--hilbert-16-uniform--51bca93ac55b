module

public import Hilbert16.Flags.ProfileCapture

@[expose] public section

/-! A recentered germ gives the same solutions on any
continuous choice of nearby representatives modulo the
latent directions. The new representatives can be holomorphic. -/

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


local notation "𝓡" => P.restore L bg q
variable {w : Point n (ι→ℂ)} {a d : β → Point n (ι→ℂ)} {r : ℝ}

theorem Capture.flex (h : P.Capture L bg q u r) (hs : P.Section L bg q w (𝓡 u) s)
    (ha : Tendsto a m (𝓝 u)) (hd : Tendsto d m (𝓝 w))
    (he : ∀ᶠ x in m,(a x).1 = (d x).1 ∧ (d x).2-(a x).2 ∈ P.offsets) :
    𝓡 ∘ a =ᶠ[m] s ∘ d := by
  refine hs.identical d hd _ (h.continuous.tendsto.comp ha) ?_
  filter_upwards [he,ha.eventually h.near] with x hx hz
  have ht := hz.change hx.2
  rwa [hx.1,Prod.mk.eta] at ht

theorem Section.capture (h : P.Section L bg q u u.2 𝓡) : P.Capture L bg q u 0 := by
  refine ⟨h.continuous,h.near,?_⟩
  have ht : Continuous (fun x : X => (x,x.2)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually h.graph] with x hx b hb hz
  have he : b = x.2 := sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  subst b;exact hx.mp hz

def centerShift (u : X) (b : Y) (x : X) : X := (x.1,x.2+(b-u.2))

theorem centerShift_analytic (x : X) : AnalyticAt ℂ (centerShift u b) x :=
  analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)

omit [Fintype ι] in
theorem centerShift_here : centerShift u b u = (u.1,b) := by simp [centerShift]

theorem Capture.center (h : P.Capture L bg q u r) (hs : P.Section L bg q (u.1,𝓡 u) (𝓡 u) s) :
    𝓡 =ᶠ[𝓝 u] s ∘ centerShift u (𝓡 u) := by
  have ht : Tendsto (centerShift u (𝓡 u)) (𝓝 u) (𝓝 (u.1,𝓡 u)) := by
    rw [← centerShift_here];exact (centerShift_analytic _).continuousAt
  refine h.flex hs tendsto_id ht (.of_forall fun x => ⟨rfl,?_⟩)
  simpa only [centerShift,id_eq,add_sub_cancel_left] using h.here.1

end Profile
end Hilbert16.Flags.Layout
