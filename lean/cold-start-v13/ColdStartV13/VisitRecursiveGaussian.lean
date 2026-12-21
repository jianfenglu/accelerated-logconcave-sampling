import ColdStartV13.VisitNormalizedProgram
import ColdStartV13.VisitDistinctReferences

/-! Structural comparison-return recursion on the exact live controller
geometry. Source scopes carry comparison centers rather than actual
unshifted query centers. Inactive references and leaves have only
unused standardized latents. -/
namespace ColdStartV13.VisitRecursiveGaussian

open ColdStartV13.VisitNormalizedProgram ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitGrid MeasureTheory ProbabilityTheory

noncomputable section

abbrev History (p d : ℕ) := Space d × (Addr p → Space d)

def referenceHistory {p d : ℕ} (a : Addr p) (h : History p d) : History p d :=
  (h.2 a,h.2)

theorem referenceHistory_measurable {p d : ℕ} (a : Addr p) :
    Measurable (referenceHistory (d:=d) a) :=
  ((measurable_pi_apply a).comp measurable_snd).prodMk measurable_snd

def extendCenters {p d : ℕ} (slot : ℕ) (prior : Addr p→Space d)
    (table : Cube p→Space d) (a : Addr p) : Space d :=
  if a.1=slot then a.2.elim (fun _ => prior a) table else prior a

def outputHistory {p d : ℕ} (slot : ℕ) (i : Clock p)
    (C : History p d × (Space d×Space d) → Cube p→Space d)
    (h : History p d × (Space d×Space d)) : History p d :=
  (C h (outIndex i),extendCenters slot h.1.2 (C h))

theorem outputHistory_measurable {p d : ℕ} (slot : ℕ) (i : Clock p)
    (C : History p d × (Space d×Space d) → Cube p→Space d) (hC : Measurable C) :
    Measurable (outputHistory slot i C) := by
  apply ((measurable_pi_apply (outIndex i)).comp hC).prodMk
  apply Measurable.of_eval
  intro a
  by_cases h : a.1=slot
  · rcases a with ⟨j,c|c⟩
    · have hRec : Measurable (fun t : History p d × (Space d×Space d) => t.1.2
          ((j,Sum.inl c) : Addr p)) :=
        (measurable_pi_apply ((j,Sum.inl c) : Addr p)).comp (measurable_snd.comp measurable_fst)
      simpa only [extendCenters,ite_eq_left h,Sum.elim_inl] using hRec
    · simpa only [extendCenters,ite_eq_left h,Sum.elim_inr,Function.comp_def] using
        (measurable_pi_apply c).comp hC
  · have hf : Measurable (fun t : History p d × (Space d×Space d) => t.1.2 a) :=
      (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)
    simpa only [extendCenters,ite_eq_right h] using hf

structure GaussianClock (d : ℕ) where
  final : Space d × (Space d×Space d) → (Space d×Space d)
  measurable : Measurable final
  preserves : ∀ x, let g := stdGaussian (Space d)
    (g.prod g).map (final ∘ Prod.mk x)=g.prod g

/-- Geometry is fixed across all stochastic histories. The two
mathematical pieces supplied per geometry are the actual implicit table
and the actual frozen-center exact clock. -/
structure ComparisonModel (A K s d : ℕ) where
  comparison : ∀ {n cfg}, Live A K s d n cfg →
    History (s*A) d × (Space d×Space d) → Cube (s*A)→Space d
  comparison_measurable : ∀ {n cfg} (live : Live A K s d n cfg), Measurable (comparison live)
  clock : ∀ {n cfg}, Live A K s d n cfg → GaussianClock d

def refTarget {p d : ℕ} {cfg : Config p d} (h : Good cfg) (i : Fin cfg.row.refs.length) : Config p d :=
  ((referCfg cfg (cfg.row.refs.get i).1).get (by
    have hc := h.1.1 (cfg.row.refs.get i) (List.get_mem _ i)
    unfold referCfg
    rw [Option.isSome_map]
    exact hc))

theorem refTarget_is_refer {p d : ℕ} {cfg : Config p d} (h : Good cfg)
    (i : Fin cfg.row.refs.length) :
    referCfg cfg (cfg.row.refs.get i).1 = some (refTarget h i) :=
  (Option.some_get _).symm

def outTarget {A K s d : ℕ} (cfg : Config (s*A) d) (i : Clock (s*A)) : Config (s*A) d :=
  outputCfg cfg (gridRows (Precision.q A K) (Precision.bits A K s) cfg 0 0) i

/-- Normalized comparison return for any finite source auxiliary subtree.
At an inactive reference no recursive draw is needed. At a terminal the
normalized placeholder is unused by the first nonterminal parent. -/
def compile {A K s d : ℕ} (M : ComparisonModel A K s d)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d), Live A K s d n cfg →
      n+k+1=K/2 → CertifiedReturn (History (s*A) d) d
  | 0,_,_,_,_ => terminal _ _
  | k+1,n,cfg,live,hdepth => by
    have hd : n+1<K/2 := by omega
    have hchild : (n+1)+k+1=K/2 := by omega
    have hGood := (liveDistinct live).1
    let φ := M.clock live
    let Ψ := fun (h : History (s*A) d) (z : Space d × Space d) => φ.final (h.1,z)
    have hΨ : Measurable (Function.uncurry Ψ) :=
      φ.measurable.comp (((measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    have hSkew (h : History (s*A) d) := φ.preserves h.1
    let refs := fun i : Fin cfg.row.refs.length =>
      if (cfg.row.refs.get i).2=0 then terminal _ _ else
        compile M hA hK hdy hcut k (n+1) (refTarget hGood i)
          (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hGood i) hd) hchild
    let outs := fun i : Clock (s*A) =>
      compile M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
        (Live.output live 0 0 i hd) hchild
    exact sourceNode live hA hK hdy hcut hd Ψ hΨ hSkew refs outs
      (fun i => referenceHistory (cfg.row.refs.get i).1) (fun i => referenceHistory_measurable _)
      (fun i => outputHistory cfg.scope.length i (M.comparison live))
      (fun i => outputHistory_measurable _ _ _ (M.comparison_measurable live))

end
end ColdStartV13.VisitRecursiveGaussian
