# Mathlib 4.12.0 para o certificado de bicirculantes

Use a distribuição Lean 4.12.0 (commit dc2533473114) e a tag pública v4.12.0 do projeto https://github.com/leanprover-community/mathlib4/releases/tag/v4.12.0. O manifesto dos commits das dependências está nesta pasta. Não inclua binários de uma versão diferente.

Em um checkout da tag, obtenha o cache seletivo:
  lake exe cache get Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean Mathlib/Algebra/Polynomial/Div.lean Mathlib/Data/ZMod/Basic.lean

Se o ambiente não conseguir compilar o utilitário Cache em C nativo, compile os módulos Cache e execute o mesmo utilitário com lake env lean --run Cache/Main.lean get, mantendo a tag e as mesmas raízes. Foram verificados 1.689 módulos transitivos no cache oficial desta execução. O cache não integra o ZIP.

Com o checkout pronto, faça a auditoria em um diretório novo. A saída de lake env printenv LEAN_PATH no checkout pode conter caminhos relativos: torne-os absolutos antes de chamar auditar.py a partir de outro diretório.
  # Execute esta linha no diretório do checkout da Mathlib:
  export MATHLIB_PATH="$(lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
  # Depois, no diretório do dossiê:
  python3 auditar.py --lean /caminho/para/lean --mathlib-path "$MATHLIB_PATH" --out nova_auditoria 06_rose

O módulo que importa a irreducibilidade ciclotômica foi testado via #check e #print axioms, com os três axiomas convencionais do Lean. A biblioteca oferece essa prova, não um axioma para a classificação pretendida.
