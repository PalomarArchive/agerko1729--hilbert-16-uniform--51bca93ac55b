module

public import Hilbert16.Flags.JointDiscs

@[expose] public section

/-! Pointwise selection and transfer of an entire family
of active and overlap tests to scalar trials. -/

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

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))


variable {γ : Type} {μ : Filter γ} {π : γ→β} {δ : ℝ}

theorem Origin.reindex (h : P.Origin bg y T φ d) (ha : Tendsto π μ m) :
    P.Origin bg y (T.reindex ha) (φ ∘ π) d := by
  obtain ⟨C,hC⟩ := h.seed.accurate
  exact ⟨h.far.comp ha,ha.eventually h.trace,⟨ha.eventually h.seed.regular,h.seed.value.comp ha,
    fun k hk hd => (h.seed.jets k hk hd).comp ha,h.seed.height.comp ha,C,ha.eventually hC⟩,
      h.target.pos,ha.eventually h.target.place,ha.eventually h.target.target,(ha.eventually h.target.reach).mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩⟩

omit [Fintype ι] in
theorem reindex_here (ha : Tendsto π μ m) {s : Filter γ} (hs : s ≤ μ)
    (ht : Tendsto π s (T.part A p i δ)) : s ≤ (T.reindex ha).part A p i δ :=
  le_inf hs (le_principal_iff.mpr (ht.eventually part_here))

def Carries (T : L.TargetFamily m B («Y»:=ι→ℂ)) (A p : ℝ) (i : Fin (n+1)) (e : Filter β) :=
  ∀ δ>0,e ≤ T.part A p i δ

omit [Fintype ι] in
theorem Carries.base (h : Carries T A p i e) : e ≤ m := (h 1 one_pos).trans part_le

omit [Fintype ι] in
theorem Carries.reindex (h : Carries T A p i e) (ha : Tendsto π μ e) :
    Carries (T.reindex (ha.mono_right h.base)) A p i μ :=
  fun _ hδ => reindex_here _ le_rfl (ha.mono_right (h _ hδ))

omit [Fintype ι] in
theorem Carries.apply {G : β → Prop} (h : Carries T A p i e)
    (hG : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,G x) : ∀ᶠ x in e,G x := by
  obtain ⟨δ,hδ,h₁⟩ := (eventually_mem_nhdsWithin.and hG).exists
  exact h₁.filter_mono (h _ hδ)

open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

theorem Carries.sweep (h : Carries T A p i e) (hp : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hu : 2 ≤ p) (hps : p ≤ (s:ℝ)) (v : Y) :
    Carries (T.sweep bg v (R s)) A (p+1) i (discs e (R s)) := by
  intro δ hδ
  have hh := hp.discs_le (v:=v) (i:=i) hg hs hA hu hps hδ
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact (discs.mono_base (h t ht)).trans hh

end Profile
end Hilbert16.Flags.Layout
