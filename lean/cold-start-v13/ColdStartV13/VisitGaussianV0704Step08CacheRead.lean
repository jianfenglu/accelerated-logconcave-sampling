import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitCacheController

namespace ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionCache
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitGaussianSupply
open MeasureTheory WithLp
noncomputable section

private theorem read_zip {U V A : Type*} (key : A→U) (test : U→Bool)
    (xs : List A) (ys : List V) (hlen : xs.length≤ys.length)
    (hi : xs.findIdx (test ∘ key)<xs.length) :
    (((xs.map key).zip ys).find? (test ∘ Prod.fst)).map Prod.snd =
      some (ys[xs.findIdx (test ∘ key)]'(hi.trans_le hlen)) := by
  induction xs generalizing ys with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hn : xs.length≤ys.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hlen
      by_cases ht : test (key x)
      · simp only [List.map_cons,List.zip_cons_cons,List.find?_cons,Function.comp_apply,
          ht,ite_true,Option.map_some,List.findIdx_cons,List.getElem_cons_zero]
      · have hf : test (key x)=false := by
          revert ht
          cases test (key x) <;> simp
        have hi' : xs.findIdx (test ∘ key)<xs.length := by
          simpa [List.findIdx_cons,Function.comp_apply,hf] using hi
        simpa [List.find?_cons,List.findIdx_cons,Function.comp_apply,hf] using ih ys hn hi'

private def matchPath {p : ℕ} (path k : List (Edge p)) : Bool :=
  @decide (path=k) (Classical.propDecidable _)

private theorem cache_read_tag {p d : ℕ} (path : List (Edge p)) (table : Cache p d) :
    cacheRead path table=(table.find? (matchPath path ∘ Prod.fst)).map Prod.snd := by
  unfold cacheRead
  apply congrArg (Option.map Prod.snd)
  apply congrArg (fun f : List (Edge p)×Vec d→Bool=>table.find? f)
  funext a
  rcases a with ⟨k,y⟩
  rfl

/-- The cached gain is exactly the named coordinate of the one
conditioned physical Gaussian array. No cache lookup takes a fresh
sample. Both sides use the *first* occurrence rule, so no stronger
uniqueness hypothesis is needed for this read identity. -/
theorem gain {p H d : ℕ} (A : ArraySpace (actualCount p H) d)
    (path : List (Edge p)) (hx : ∃ w,(path,w)∈physicalWeights p H) :
    cacheRead path (cacheFromProjected (physicalWeights p H) (rowList A)).2 =
      some (ofLp (readBlock (pickSlot H path) A)) := by
  classical
  let L := physicalWeights p H
  let pick := matchPath path ∘ (Prod.fst : WeightedPath p→List (Edge p))
  have h : L.findIdx pick<L.length := by
    apply List.findIdx_lt_length_of_exists
    obtain ⟨w,hw⟩:=hx
    exact ⟨(path,w),hw,by simp [pick,matchPath]⟩
  have hlen : L.length≤(rowList A).tail.length := by
    simp only [L,List.length_tail,rowList,List.length_ofFn,actualCount]
    omega
  have hFind := read_zip Prod.fst (matchPath path) L (rowList A).tail hlen h
  rw [cache_read_tag]
  change (((L.map Prod.fst).zip (rowList A).tail).find?
      (matchPath path ∘ Prod.fst)).map Prod.snd=some (ofLp (readBlock (pickSlot H path) A))
  have hIndex : (pickSlot H path).val=L.findIdx pick+1 := by
    unfold pickSlot
    apply congrArg (fun n : ℕ=>n+1)
    apply congrArg (fun f : WeightedPath p→Bool=>L.findIdx f)
    funext x
    exact decide_eq_decide.mpr Iff.rfl
  have hi : L.findIdx pick+1<actualCount p H := by
    rw [←hIndex]
    exact (pickSlot H path).isLt
  have hSlot : (⟨_,hi⟩ : Fin (actualCount p H))=pickSlot H path := Fin.ext hIndex.symm
  rw [hFind,List.getElem_tail]
  apply congrArg some
  funext b
  let F : Fin (actualCount p H)→Vec d := fun i k=>A (i,k)
  have hList : L.findIdx pick+1<(List.ofFn F).length := by
    rw [List.length_ofFn]
    exact hi
  have hEval : (List.ofFn F)[L.findIdx pick+1]'hList=F ⟨_,hi⟩ :=
    List.getElem_ofFn hList
  change ((List.ofFn F)[L.findIdx pick+1]'hList) b=A (pickSlot H path,b)
  exact (congrFun hEval b).trans (congrArg (fun i : Fin (actualCount p H)=>A (i,b)) hSlot)

theorem root {p H d : ℕ} (A : ArraySpace (actualCount p H) d) :
    (cacheFromProjected (physicalWeights p H) (rowList A)).1=ofLp (readBlock (rootSlot p H) A) := by
  change (rowList A).headD 0=_
  unfold rowList
  have hCount : 0<actualCount p H := by unfold actualCount;omega
  have hi : 0<(List.ofFn (fun (i : Fin (actualCount p H)) j=>A (i,j))).length := by
    simpa only [List.length_ofFn] using hCount
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_eq_getElem hi,List.getElem_ofFn]
  rfl

theorem absent {p H d : ℕ} (A : ArraySpace (actualCount p H) d)
    (path : List (Edge p)) (hx : ¬∃ w,(path,w)∈physicalWeights p H) :
    cacheRead path (cacheFromProjected (physicalWeights p H) (rowList A)).2=none := by
  classical
  rw [cache_read_tag]
  change ((((physicalWeights p H).map Prod.fst).zip (rowList A).tail).find?
      (matchPath path ∘ Prod.fst)).map Prod.snd=none
  suffices h : (((physicalWeights p H).map Prod.fst).zip (rowList A).tail).find?
      (matchPath path ∘ Prod.fst)=none by rw [h];rfl
  apply List.find?_eq_none.mpr
  intro a ha he
  have hkey : path=a.1 := @of_decide_eq_true (path=a.1) (Classical.propDecidable _) he
  obtain ⟨q,hq,hq'⟩:=List.mem_map.mp (List.of_mem_zip ha).1
  exact hx ⟨q.2,by rwa [hkey,←hq']⟩

def cachedGain {p H d : ℕ} (path : List (Edge p)) (A : ArraySpace (actualCount p H) d) :
    V (Fin d) :=
  toLp 2 ((cacheRead path (cacheFromProjected (physicalWeights p H) (rowList A)).2).getD 0)

theorem gain_measurable {p H d : ℕ} (path : List (Edge p)) :
    Measurable (cachedGain (H:=H) (d:=d) path) := by
  classical
  by_cases h : ∃ w,(path,w)∈physicalWeights p H
  · have e : cachedGain (H:=H) (d:=d) path=readBlock (pickSlot H path) := by
      funext A
      simp only [cachedGain,gain A path h,Option.getD_some,WithLp.toLp_ofLp]
    rw [e]
    exact (readBlock (pickSlot H path)).continuous.measurable
  · have e : cachedGain (H:=H) (d:=d) path=(fun _=>0) := by
      funext A
      simp only [cachedGain,absent A path h,Option.getD_none,WithLp.toLp_zero]
    rw [e]
    exact measurable_const

/-- Prepared executed cache, with the exact original rank-one
conditioning, yields its actual root draw and every native gain
coordinate. The only input is the original global realization. -/
theorem prepared {p H d : ℕ} (hp : 1≤p) (t : ℕ) (g₁ g₂ : ℝ) (P : Vec d)
    (w : Realization d) :
    let A:=conditionedPhysicalArray p H t g₁ g₂ P w
    let C := (prepareCacheRun (p:=p) H P (ColdStartV13.VisitOuterArithmetic.sampleLength (1/16) g₁ g₂)
      (rowList (indexedArray p t (actualCount p H) w))).value
    C.1=ofLp (readBlock (rootSlot p H) A) ∧
      ∀ path, (∃ a,(path,a)∈physicalWeights p H) →
        cacheRead path C.2= some (ofLp (readBlock (pickSlot H path) A)) := by
  intro A C
  have e : C=cacheFromProjected (physicalWeights p H) (rowList A) :=
    preparedCache_exact_conditionedArray hp H t g₁ g₂ P w
  rw [e]
  exact ⟨root A,fun path h=>gain A path h⟩
end
end ColdStartV13.VisitGaussianV0704Step08CacheRead
#print axioms ColdStartV13.VisitGaussianV0704Step08CacheRead.gain
#print axioms ColdStartV13.VisitGaussianV0704Step08CacheRead.prepared
