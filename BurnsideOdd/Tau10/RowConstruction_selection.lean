import BurnsideOdd.Tau10.RowAssembly_row
import BurnsideOdd.Tau11.LayoutKernel_landed

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem unprepared (floor : 377 ≤ n) (g : ProductCuts w) (hp : ¬ w.prepared) :
    ∃ (o : Operands w) (p : Spelling m), UnpreparedSpelling g o p ∧
      g.X = p.words.flatten ∧ p.near <+: o.A ∧ p.far <:+ o.B := by
  obtain ⟨A,B,ca,cb,hl,he,hr⟩ := g.win.1.2.1
  let o : Operands w := ⟨A,B,ca,cb,hl,he,hr⟩
  let p : Spelling m := ⟨w.left,w.side,[],[],[],w.right⟩
  have can := Final.comp_ih2 s.val (s.val.dec (k+1)) (by decide) (by omega)
  obtain ⟨tri,ea,eb,rd,_⟩ := s.val.ih10 (k+1) le_rfl A B (can ca) (can cb)
  let d := s.val.dec (k+1) A B
  change A = d.A' ++ d.D₁ ++ d.X at ea
  change B = FreeGroup.invRev d.X ++ d.D₂ ++ d.B' at eb
  change FreeGroup.reduce (A ++ B) = (d.A' ++ d.D₁) ++ (d.D₂ ++ d.B') at rd
  have tr : (ctxR s.val).Tri d.D₁ d.D₂ w.side := by rw [← he, ctxR_Tri]; exact tri
  rw [hl] at ea rd
  rw [hr] at eb rd
  obtain ⟨fw,_⟩ := g.win.1.2.2.2.1
  obtain ⟨eq,_,_,anc⟩ := fw.2.2.2.2.2.1
  rcases anc with ⟨_,l,mid,r⟩ | ⟨bad,_⟩
  · refine ⟨o,p,⟨rfl,by simp [l,mid,r],ea,eb,tr,rd⟩,?_,?_,?_⟩
    · simpa [p,Spelling.words,l,mid,r,List.append_assoc] using eq
    · exact ⟨d.D₁ ++ d.X,by simpa [o,p,List.append_assoc] using ea.symm⟩
    · exact ⟨FreeGroup.invRev d.X ++ d.D₂, eb.symm⟩
  · exact (hp bad).elim

theorem copy_cuts (g : ProductCuts w) :
    seg (output w) g.raw g.rawEnd = seg g.X g.pp g.qq ∧
    g.rawEnd + g.sR.length = g.s₃ := by
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq,last,eq,_⟩ := st.1
  have mid := length_seg g.X pq last
  have len := congrArg List.length eq
  rw [length_seg _ ord bound] at len
  simp only [List.length_append,mid] at len
  have ends : g.rawEnd + g.sR.length = g.s₃ := by
    unfold ProductCuts.rawEnd ProductCuts.raw
    omega
  have eq' := eq
  rw [List.append_assoc] at eq'
  obtain ⟨_,right⟩ := seg_split _ _ _ ord bound eq'
  obtain ⟨copy,_⟩ := seg_split _ _ _ (by unfold ProductCuts.rawEnd ProductCuts.raw at ends; omega) bound right
  exact ⟨by simpa [ProductCuts.raw,ProductCuts.rawEnd,mid] using copy, ends⟩

end BurnsideOdd.TenRows.RowConstruction
