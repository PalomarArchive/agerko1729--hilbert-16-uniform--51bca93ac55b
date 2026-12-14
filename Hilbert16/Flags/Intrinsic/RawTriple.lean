module

public import Hilbert16.Flags.Intrinsic.RawRegister
public import Hilbert16.Flags.Intrinsic.GateTriple
public import Hilbert16.Flags.Intrinsic.MirrorTriple
public import Hilbert16.Flags.FibreReflection
public import Hilbert16.Flags.SeamFibre

@[expose] public section

/-! A family of forward-ray tests can preserve one anchor
while its independent ordinary requests vary. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι)
local notation "Y" => (ι → ℂ)
variable (g : α → ℂ × (ι→ℂ) → ι→ℂ) (b : (ι→ℂ) → (ι→ℂ)) (d k : ℕ)
local notation "G" => rawGate L bg y P g b
variable [l.NeBot]
attribute [local irreducible] sampleBorder Moving.MasterTrial Moving.Tracks Moving.Similar Moving.points

def GeneratesBatch (F : L.RaySet bg y) :=
  F.Reflects ∧ F.Linked ∧
  (∃ φ : F.β → ℂ → Y,Tendsto (uncurry φ) (F.T.points 0 (F.T.zone 0)) (𝓝 (lift y)) ∧
    F.X 0 = base L bg (fun _ => F.a) φ b ∧
    F.input = (fun i x => inputRow L bg P g k F.a (φ x.1) i x.2) ∧
    F.T.ForwardLanding bg y P F.a k (state g (fun _ => F.a) φ) φ) ∧
  (∀ t : PanelGate l,t.Enables F.A F.B F.U d k → F.a ∈ t.anchors F.A F.B F.U →
    ∀ J : Set Y,(∃ K ⊆ J,F.T.Endpoints F.X K) → F.T.TravelsIndividually F.W F.X ((G).register t).panel J)

def rawTriple : L.GateTriple bg y :=
  ⟨G,fun d k => {F | GeneratesBatch L bg y P g b d k F}⟩

variable {L bg y P g b d k} {M A B p U q ε R₀ : ℝ} {φ : β→ℂ→ι→ℂ}
  {N : ℕ} {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "R" => rawTriple L bg y P g b
local notation "𝒜" => (Prod.fst : α × β→α)
local notation "Φ" => (φ ∘ (Prod.snd : α × β→β))
local notation "τ" => (tendsto_fst : Tendsto 𝒜 (SProd.sprod l m) l)
local notation "D" => restored P L bg 𝒜 τ d k (state g 𝒜 Φ) Φ
local notation "Z" => base L bg 𝒜 Φ b

variable [m.NeBot] {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
  {ht : (restored P L bg (Prod.fst : α × β→α) (tendsto_fst : Tendsto Prod.fst (l ×ˢ m) l)
    d k (state g Prod.fst (φ ∘ Prod.snd)) (φ ∘ Prod.snd)).Data bg y M A B p d N}
  (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
  (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
  (hg : Carrier L B y bg P g y) (hk : d ≤ k) (hf : Pilot m B y φ)
  (hh : Pilot (l ×ˢ m) B y (φ ∘ Prod.snd))
include hb hc hr hg hk hf hh
theorem generates_fibres (h : FamilyVoyage D Z ht T ε S E) :
    ∀ᶠ a in l,∀ u : OnFibre («D»:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) Z a,
      ∀ ha,u.packet ht h.low Z ha ∈ (R).rays d k := by
  have hz : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z) = star (bg j z) := hc.symm ▸ ht.symmetry
  have hm := h.bounds.reflect_fibres h.site h.back ht h.low Z (hh.end_mirror hb hr hz)
  have hj := (hg.fromPilot hh τ).1
  have hv := h.held.forward_fibres h.site h.back ht h.bounds h.room h.low rfl rfl hj hk
    ((hg.fixedStates (k+2)).mono fun _ hs => (Batch.of_seam hf.seam (k+2)).state hs)
  have hF := generates_rays ht h.low h.site h.bounds h.back hb hc hr hg h.room h.held hk hh
  filter_upwards [hv,h.bounds.linked_fibres h.site h.back ht h.low Z,hm,Moving.outer (h.paths.and hF)] with a hv hl hm he u ha
  let W := T.fibre a
  have π : Tendsto (fun x : (β × ℝ) × ℂ => (x.1.1,x.2)) (W.points 0 (W.zone 0)) (late m B) :=
    late.arrives (tendsto_fst.comp (W.anchor _ _))
      ((onward.real.comp (T.fibre_onward a 0)).eventually_ge_atTop (-B))
      (onward.height.comp (T.fibre_onward a 0))
  refine ⟨hm u ha,hl u ha,⟨fun x => φ x.1,hf.limit.comp π,rfl,rfl,hv⟩,?_⟩
  intro t hA hx J hJ
  apply OnFibre.individuals (S:=(G).samples t) (E':=(G).individuals t) ht h.low Z u _ hJ
  filter_upwards [he,ha] with x hx' ha
  obtain ⟨⟨w,_⟩,hw⟩ := hx'
  refine ⟨w,d,k,hw w,hA,?_⟩
  change (T.fibre a).a x ∈ t.anchors A R₀ U
  rwa [ha]

end Hilbert16.Flags.RealProfile
