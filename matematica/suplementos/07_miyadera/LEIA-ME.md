# Miyadera – certificado integral / full certificate

**Resultado existente.** Uma chave uniforme de n respostas V/F, sem três iguais e com excedente de V exatamente 1. Para todo n ímpar ≥9, a única aposta ótima é F na 3ª e antepenúltima posições e V nas demais. Não corresponde à conjectura geral com pesos variáveis. O manuscrito anterior com Fourier/Arb permanece preservado; este certificado usa outro argumento para o MESMO resultado.

**Como ler.** O PDF explica a prova. Cada posição vota V ou F com o total de chaves que a contêm. Um autômato de cinco estados conta essas chaves. Ao inserir letras fictícias exclusivamente para a indução, basta verificar 57 perfis de um tabuleiro 9×9 (não 57 tamanhos de prova): cada perfil é provado para infinitos comprimentos livres por um polinômio com coeficiente constante positivo e demais coeficientes não negativos. Portanto o certificado não se limita a uma tabela de simulações. Índices Lean começam em 0.

**Reprodução.** Instale uma distribuição oficial Lean 4.12.0 (commit dc2533473114). Execute `LEAN_BIN=/caminho/lean bash verify.sh`. Nenhuma dependência externa além da biblioteca padrão, sem Mathlib, GMP ou Arb. Os .olean não são distribuídos. O script copia os oito fontes para um diretório temporário novo e recompila na ordem explícita; o binário não é buscado na internet. A última declaração é `M.teacher_unique`, e o resultado inclui a positividade da contagem de chaves, além de maximalidade e unicidade entre todas as apostas. Como o denominador é positivo e comum, isto equivale à maximização da esperança uniforme.

**Formal declarations** (the source-map table gives lines):
- Transfer: DP literal dos estados/surplus, decomposição esquerda/direita;
- Walk: simetria/paridade e identidade exata da razão adjacente;
- Profile: expansão de cada núcleo de comprimentos pequenos como combinação de contagens de passeios;
- Certificate: polinômios em aritmética inteira, soundness da eliminação de denominadores e positividade;
- Sign: valida os perfis por `decide` no kernel e faz indução por l+r;
- Semantics: chaves reais, votos e equivalência com contagem DP;
- Main: maximização e unicidade pela soma dos ganhos; denominador positivo;
- TeacherFinal: enumeração sem duplicidade, transposição da soma de acertos por posição/chave; resultado literal.

Os únicos axiomas reportados para a declaração principal são propext, Classical.choice e Quot.sound. Não há axiomas específicos do problema nem evidência binária externa. O suplemento está em revisão privada e não foi publicado.

