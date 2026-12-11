import BurnsideOdd.Tau11.AssemblyGeometry
import BurnsideOdd.Tau11.GapStage
import BurnsideOdd.Sp12AOHat
import BurnsideOdd.FinWideB
import BurnsideOdd.Sp12C

namespace BurnsideOdd.LayoutCuts
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

noncomputable abbrev output (w : AssemblyGeometry.Window s) :=
  RunCls.Cw s.val (s.val.dec (k+1)) w.left w.side w.right

noncomputable abbrev markStart (w : AssemblyGeometry.Window s) (j : ℕ) :=
  w.q + w.kr % w.V.length + j*w.V.length

def rawCut {w : AssemblyGeometry.Window s} (g : ProductCuts w) (i : ℕ) := g.raw + (i-g.pp)

theorem window_word (w : AssemblyGeometry.Window s) :
    seg (output w) w.q (w.q+11*w.V.length) = GapMid.pw w.V 11 ∧
    w.q+11*w.V.length ≤ (output w).length := by
  have eq := P719.decomp (output w) w.left w.right
  have mid : P719.dM (output w) w.left w.right = w.L ++ GapMid.pw w.V 11 ++ w.R :=
    w.pre.2.2.2.1
  rw [mid] at eq
  have full : output w = (P719.lcp (output w) w.left ++ w.L) ++ GapMid.pw w.V 11 ++
      (w.R ++ P719.dQ (output w) w.left w.right) := by simpa only [List.append_assoc] using eq
  have size := congrArg List.length full
  have word := GapMid.seg_eq full
  change seg (output w) ((P719.lcp (output w) w.left).length + w.L.length) _ = _ ∧
    (P719.lcp (output w) w.left).length + w.L.length + 11*w.V.length ≤ _
  simp only [List.length_append, length_pw] at size word
  exact ⟨word, by omega⟩

theorem grid_word (w : AssemblyGeometry.Window s) (j : ℕ)
    (fits : markStart w j + w.mark.length ≤ w.q+11*w.V.length) :
    seg (output w) (markStart w j) (markStart w j + w.mark.length) = w.mark := by
  let i := w.kr % w.V.length + j*w.V.length
  have zi : markStart w j = w.q+i := by dsimp [i,markStart]; omega
  have bound : i+w.mark.length ≤ 11*w.V.length := by omega
  obtain ⟨win,lim⟩ := window_word w
  have h := GapMid.split3 (output w) (show w.q ≤ w.q+11*w.V.length by omega) lim
  rw [win] at h
  have qlen : ((output w).take w.q).length = w.q := by simp only [List.length_take]; omega
  have shifted := GapMid.seg_shift h (r:=i) (l:=w.mark.length) (by rwa [length_pw])
  rw [qlen,←zi] at shifted
  rw [shifted]
  have rot : w.V.rotate w.kr = w.mark ++ w.G := w.pre.2.2.1.2.2.2.1
  have le := congrArg List.length rot
  rw [List.length_rotate,List.length_append] at le
  apply List.ext_getElem?
  intro t
  by_cases ht : t < w.mark.length
  · rw [seg,List.getElem?_drop,List.getElem?_take_of_lt (by omega),S71.getElem?_pow (by omega)]
    have spell : (w.V.rotate w.kr)[t]? = w.mark[t]? := by rw [rot,List.getElem?_append_left ht]
    rw [←spell, ← pw_of_lt (by rw [List.length_rotate]; omega), pw_rotate w.pre.2.1.1.length_pos]
    apply pw_congr
    simp [i,Nat.add_mod]
  · rw [List.getElem?_eq_none (by rw [GapMid.length_seg _ (by omega) (by rw [length_pw]; omega)]; omega),
      List.getElem?_eq_none (by omega)]

theorem raw_coordinates {w : AssemblyGeometry.Window s} (g : ProductCuts w) :
    g.pp ≤ g.qq ∧ g.qq ≤ g.X.length ∧ g.rawEnd ≤ (output w).length ∧
    seg (output w) g.raw g.rawEnd = seg g.X g.pp g.qq := by
  obtain ⟨start, stop, pq, bound, copy, _, _, _, _⟩ := g.win.1.2.2.2.1.2.1.1
  change g.s₃ ≤ (output w).length at stop
  have h : seg (output w) g.s₀ g.s₃ = g.sL ++ (seg g.X g.pp g.qq ++ g.sR) := by
    simpa only [List.append_assoc] using copy
  obtain ⟨_,rest⟩ := GapMid.seg_split _ _ _ start stop h
  have len := GapMid.length_seg g.X pq bound
  have size := GapMid.length_seg (output w) start stop
  rw [h] at size
  simp only [List.length_append,len] at size
  obtain ⟨raw,_⟩ := GapMid.seg_split _ _ _ (by omega) stop rest
  rw [len] at raw
  exact ⟨pq,bound,by dsimp [ProductCuts.rawEnd,ProductCuts.raw]; omega,raw⟩

theorem raw_word {w : AssemblyGeometry.Window s} (g : ProductCuts w) {a b : ℕ}
    (lo : g.pp ≤ a) (ab : a ≤ b) (hi : b ≤ g.qq) :
    seg g.X a b = seg (output w) (rawCut g a) (rawCut g b) := by
  obtain ⟨pq,bound,stop,copy⟩ := raw_coordinates g
  have e : g.pp + (g.rawEnd - g.raw) = g.qq := by dsimp [ProductCuts.rawEnd]; omega
  have h := L718.seg_aligned stop (show g.raw ≤ g.rawEnd by dsimp [ProductCuts.rawEnd]; omega)
    (by rwa [e]) (by rwa [e]) (i:=rawCut g a) (ℓ:=b-a)
    (by dsimp [rawCut]; omega) (by dsimp [rawCut,ProductCuts.rawEnd]; omega)
  convert h.symm using 2 <;> dsimp [rawCut] <;> omega

theorem housed_mark {w : AssemblyGeometry.Window s} (g : ProductCuts w) (j : ℕ) {a b : ℕ}
    (lo : g.pp ≤ a) (hi : b ≤ g.qq)
    (h1 : rawCut g a ≤ markStart w j) (h2 : markStart w j+w.mark.length ≤ rawCut g b)
    (fits : markStart w j+w.mark.length ≤ w.q+11*w.V.length) (ab : a ≤ b) :
    w.mark <:+: seg g.X a b := by
  rw [raw_word g lo ab hi,←grid_word w j fits]
  exact seg_sub _ h1 h2

end BurnsideOdd.LayoutCuts
