import BurnsideOdd.TwoWideC
import BurnsideOdd.ThickWide
import BurnsideOdd.CoreWideE
import BurnsideOdd.Cnt4
import BurnsideOdd.TightWideD

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def SeamExit (A L : Wd m) : Prop :=
  ∃ s : ℕ, L.length ≤ s ∧ s ≤ A.length ∧ S47.Short (ctxR T) (3*τ) (S71d.seg A L.length s) ∧
    (s = A.length ∨ ∃ P₂ w₁ S₂ : Wd m, A = P₂ ++ w₁ ++ S₂ ∧ P₂.length = s ∧
      (ctxR T).MaxOcc P₂ w₁ S₂)

variable (dec : Wd m → Wd m → Dec10 m)

theorem exit_count (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr : ℕ}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R) (ht : Tight T V)
    (hf : TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr)
    (ex : SeamExit T A L) : False := by
  have hfc := leftIsoFailC_of T dec hτ hn fw ht hf
  obtain ⟨P,u,S,D,z,pp,x,f,h1,h2,h3,h4,h5,h6,h7,h8,hBase,hMid,h11,h12,hUpper,hTop,h15,hLarge,hWide,hWider,hE,
    c,hc,fc,big,cnt,_⟩ := hfc
  obtain ⟨_,nr,data,_,_,_,_,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D' := Loc4.patD_rotV T hC nr data
  have yw : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := D'.w_le
  have tw : τ*(a₀++a₁).length ≤ (w0 a₀ a₁ τ).length := by have := D'.t_le; rwa [ctxR_τ] at this
  have fL : f < L.length := by omega
  obtain ⟨s, Ls, sA, short, fin⟩ := ex
  obtain ⟨Pz,Sz,ofr,ef⟩ := h12
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=Pz.length+z.length)
  have hA : f + z.length ≤ A.length := by
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have midb : min s (f+z.length) < L.length + 3*τ*c.length := by
    have sub1 : S71d.seg A L.length (min s (f+z.length)) <:+: z := by
      have h0 := S71d.seg_sub A (show f ≤ L.length by omega) (Nat.min_le_right s (f+z.length))
      rwa [zseg] at h0
    have sub2 : S71d.seg A L.length (min s (f+z.length)) <:+: S71d.seg A L.length s :=
      S71d.seg_sub A le_rfl (Nat.min_le_left _ _)
    have h := short c hc _ sub2 (S71.fracPower_infix fc sub1)
    rw [S71d.length_seg A ((Nat.min_le_left _ _).trans sA)] at h
    have : 3*τ*c.length = 3*τ*c.length := rfl
    omega
  have cpos : 0 < c.length := S47.root_pos hC hc
  have big' : (5*τ+3)*c.length ≤ z.length := big
  by_cases inside : f + z.length ≤ s
  · have e1 : min s (f+z.length) = f + z.length := Nat.min_eq_right inside
    rw [e1] at midb
    have : (5*τ+3)*c.length = (τ+2)*c.length + 3*τ*c.length + (τ+1)*c.length := by ring
    nlinarith
  · have sl : s < A.length := by omega
    rcases fin with hs | ⟨P₂,w₁,S₂,hA₂,hP₂,hmax⟩
    · omega
    obtain ⟨a₂,ha₂,fa₂⟩ := hmax.1
    have ov := hC.occ_overlap (ofr.1.symm.trans hA₂) ofr.2.1 hc fc hmax ha₂ fa₂ (by omega)
    rw [ctxR_τ] at ov
    have mn : (τ+1) * min c.length a₂.length ≤ (τ+1) * c.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    have e1 : min s (f+z.length) = s := Nat.min_eq_left (by omega)
    rw [e1] at midb
    have : (5*τ+3)*c.length = (τ+2)*c.length + 3*τ*c.length + (τ+1)*c.length := by ring
    nlinarith

end BurnsideOdd.TwoWide
