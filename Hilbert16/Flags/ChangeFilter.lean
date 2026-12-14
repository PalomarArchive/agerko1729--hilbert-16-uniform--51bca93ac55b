module

public import Hilbert16.Flags.Nearby
public import Hilbert16.Realization.Moving.Prepare

@[expose] public section

/-! The data prescribing a test path do not involve the underlying filter. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
variable {α β : Type*} {l k : Filter α} {f : Frame α} {n : ℕ}

structure SameRule (L : Layout f l n) (G : Layout f k n) : Prop where
  scale : L.scale = G.scale
  child : L.child = G.child
  coeff : L.coeff = G.coeff

lemma sameRule_nearby [TopologicalSpace α] [k.NeBot] (L : Layout f l n)
    (h : Nearby f l k) (hd : f.Decided k) : L.SameRule (h.layout L hd) :=
  ⟨rfl,rfl,rfl⟩

namespace SameRule
variable {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {i j : Fin (n+1)} {m : ℕ} {a : α} {b : Fin (n+1) → ℂ → ℂ}
  {A B C U p M ε : ℝ} {N : ℕ}
include h

lemma symm : G.SameRule L := ⟨h.scale.symm,h.child.symm,h.coeff.symm⟩

lemma dep : L.dep = G.dep := by unfold Layout.dep; rw [h.scale]

lemma map_chain (c : L.Chain i j m) : G.Chain i j m := by
  induction c with
  | free h' => exact .free (h.dep ▸ h')
  | step h' _ ih => exact .step (h.dep ▸ h') (h.child ▸ ih)

lemma chain : L.Chain = G.Chain := by
  funext i j m
  exact propext ⟨h.map_chain,h.symm.map_chain⟩

lemma root : L.root = G.root := by unfold Layout.root; simp only [h.chain]
lemma depth : L.depth = G.depth := by unfold Layout.depth; simp only [h.chain]
lemma caps : L.Caps = G.Caps := by unfold Caps; rw [h.dep,h.child]
lemma capped : L.capped = G.capped := by unfold Layout.capped; rw [h.caps]
lemma cap : L.cap = G.cap := by
  funext i
  by_cases hi : L.capped i
  · obtain ⟨j,hj⟩ := hi
    rw [L.cap_eq hj,G.cap_eq (h.caps ▸ hj),h.child]
  simp only [Layout.cap,← h.capped,hi,↓reduceDIte]
lemma tower : L.tower = G.tower := by unfold Layout.tower; rw [h.depth,h.scale,h.root]
lemma anchorLog : L.anchorLog = G.anchorLog := by unfold Layout.anchorLog; rw [h.scale]
lemma gap : L.gap = G.gap := by unfold Layout.gap; rw [h.anchorLog]
lemma eta : L.eta = G.eta := by unfold Layout.eta; rw [h.gap,h.scale,h.cap,h.anchorLog]
lemma anchorCap : L.anchorCap = G.anchorCap := by unfold Layout.anchorCap; rw [h.eta,h.scale,h.cap]
lemma slow : L.slow = G.slow := by
  unfold Layout.slow Layout.dep
  rw [h.anchorLog,h.scale,h.tower,h.capped,h.gap,h.anchorCap]
lemma rule : L.rule = G.rule := by
  unfold Layout.rule Layout.dep
  rw [h.slow,h.scale,h.coeff,h.depth,h.root,h.capped,h.eta,h.cap]

lemma path : L.path = G.path := by
  funext a b i s
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule,G.path_rule,h.rule]
    exact G.rule_congr (fun _ => rfl) (fun j hj _ => ih _ hj)

lemma realPath : L.realPath = G.realPath := by unfold Layout.realPath; rw [h.path]
lemma rate : L.rate = G.rate := by unfold Layout.rate; rw [h.realPath]
lemma sideFn : L.sideFn = G.sideFn := by unfold Layout.sideFn; rw [h.path]
lemma level : L.sideLevel = G.sideLevel := by unfold sideLevel sideRe; rw [h.sideFn]
lemma sector : L.FirstSector = G.FirstSector := by unfold FirstSector; rw [h.rate,h.path]
lemma angular : L.angularStrip = G.angularStrip := by unfold angularStrip; rw [h.rate]

lemma fixed (H : L.Fixed M) : G.Fixed M := by
  obtain ⟨ha,hb,hc,hd⟩ := H
  rw [h.dep,h.coeff,h.child] at hb hc hd
  exact ⟨ha,hb,hc,hd⟩

lemma geo (H : L.Geometry a b i B C A p ε) : G.Geometry a b i B C A p ε := by
  obtain ⟨ha,hb,hc⟩ := H
  unfold phase sideRe at ha
  rw [h.rate,h.path,h.sideFn] at ha
  rw [h.rate,h.path] at hb
  rw [h.rate,h.dep] at hc
  exact ⟨ha,hb,hc⟩

lemma slab {O ψ} (H : L.SlabData a b i O ψ B C) : G.SlabData a b i O ψ B C := by
  obtain ⟨ha,hb,hc⟩ := H
  rw [h.rate] at ha hb hc
  rw [h.path] at hb
  rw [h.realPath] at hc
  exact ⟨ha,hb,hc⟩

lemma strip {F D z side} (H : L.Strip M U ε N j C F D z side) :
    G.Strip M U ε N j C F D z side := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩ := H
  rw [h.dep,h.child] at hj hk
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩

lemma along {T : ℝ} (H : L.Along a b M A B C U ε N i T) :
    G.Along a b M A B C U ε N i T := by
  obtain ⟨ha,hb,hc,hd,he⟩ := H
  unfold gapAt at hc
  rw [h.realPath] at ha hb hc hd
  rw [h.dep,h.child] at hd
  rw [h.sector,h.realPath,h.rate,h.path,h.sideFn] at he
  exact ⟨ha,hb,hc,hd,fun j z hz => h.strip (he j z hz)⟩

def test (D : L.TestPath a b A B U p) : G.TestPath a b A B U p where
  M := D.M
  N := D.N
  fixed := h.fixed D.fixed
  leading := D.leading
  exponent := D.exponent
  order := D.order
  rates := h.realPath ▸ D.rates
  gaps := h.realPath ▸ D.gaps
  along i hi := h.along (D.along i hi)
  ray := by rw [← h.path,← h.realPath]; exact D.ray
  band := D.band
  log := h.path ▸ D.log
  side := h.sideFn ▸ D.side
  outer := h.rate ▸ D.outer
  left := D.left
  level := h.level ▸ D.level
  strip := by
    rw [← h.sector,← h.realPath,← h.rate,← h.path,← h.sideFn]
    exact fun _ _ hz => h.strip (D.strip _ _ hz)
  status i := ⟨h.geo (D.geo i), D.inner i, D.zero i, h.path ▸ h.slab (D.slab i),
    by rw [← h.angular,← h.path,← h.rate]; exact D.deriv i⟩

def moving {m : Filter β} (T : L.Moving m A B U p) : G.Moving m A B U p where
  a := T.a
  b := T.b
  D x := h.test (T.D x)
  M := T.M
  N := T.N
  common := T.common
  d := T.d
  start := T.start
  large := h.realPath ▸ T.large
  gaps := h.realPath ▸ T.gaps

end SameRule
end Hilbert16.Flags.Layout
