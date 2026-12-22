import BurnsideOdd.Tau10.EqualityRows_border

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71 S71d GapMid WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

theorem face_scan85 (odd : n%2=1) (floor : 377≤n) {Z F P x b mid donor : Wd m}
    (a : Face s Z P b mid) (f : FactorTurn s F P x b)
    (canF : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) (old : Z∈(ctxR s.val).Can)
    (cap : a.bare.length<32*b.length) (center : mid.length<12*b.length)
    (root : donor∈(ctxR s.val).Root) (mark : GapMid.pw donor 10 <:+: mid)
    (near : a.trim.length<10*b.length) (seed : 11*b.length≤x.length)
    (opposite : 2*(n*b.length-x.length-a.bare.length) ≤ n*b.length+142*b.length)
    (far : a.farTrim.length<10*b.length) {K E : ℕ}
    (ke : K≤E) (end' : E≤(a.pre++mid).length)
    (nf : ¬(ctxR s.val).IsFrac (seg Z K E))
    (band : S47.Short (ctxR s.val) 12 (seg Z K (a.pre++mid).length)) :
    f.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) := by
  have length := congrArg List.length a.word
  simp only [List.length_append] at length end'
  have sz := congrArg List.length a.split
  simp only [List.length_append] at sz
  have sp := GapMid.split3 Z ke (by omega : E≤Z.length)
  obtain ⟨i,j,c,maximal,last,ij,hc,fc,eq,lo,up,ld,em,jm,limit,_,read,W,_⟩ :=
    seam_occ odd floor a f canF old cap center root mark near seed sp nf
      (by rw [List.length_append,List.length_take,GapMid.length_seg _ ke (by omega),List.length_append];omega)
  have li : K < i := by rw [List.length_take] at lo;omega
  have ei : i≤(a.pre++mid).length := by rw [List.length_append];omega
  have short := band _ hc _ (seg_sub Z li.le le_rfl) read
  rw [GapMid.length_seg _ ei (by simp [List.length_append];omega),List.length_append,eq] at short
  have threshold := Nat.mul_le_mul_right b.length floor
  have B := bounded85 odd floor f canF maximal last ij hc fc eq ld em W (by omega)
  exact ⟨factor_W_can f floor,B⟩

end BurnsideOdd.TenRows.EqualityRows
