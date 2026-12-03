"""12-03-2026: reference-label rate plots from reproduced outputs; task-clustered intervals."""
from pathlib import Path
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
E=Path(__file__).resolve().parents[1];a=json.loads((E/'results/analysis.json').read_text())['models']['gpt-6-astra']
fig,axes=plt.subplots(1,2,figsize=(11,4.6),layout='constrained')
families=[f for f,v in a['M2']['families'].items() if v['detection']]
for j,(mode,color) in enumerate([('M2','#2458a6'),('M1','#c45228')]):
 for i,f in enumerate(families):
  r=a[mode]['families'][f]['detection'];p=r['rate'];axes[0].errorbar(p,i+(j-.5)*.19,xerr=[[p-r['ci'][0]],[r['ci'][1]-p]],fmt='o',color=color,capsize=3,label=mode if i==0 else None)
 for i,f in enumerate(['identity','rewrites','equivalent','pooled']):
  r=a[mode]['false_alarms'][f];p=r['rate'];axes[1].errorbar(p,i+(j-.5)*.19,xerr=[[p-r['ci'][0]],[r['ci'][1]-p]],fmt='o',color=color,capsize=3,label=mode if i==0 else None)
axes[0].set_yticks(range(len(families)),[f.replace('_',' ') for f in families]);axes[0].set_title('Detection by seeded family');axes[0].set_xlabel('Fraction flagged (higher detects more seeded labels)')
axes[1].set_yticks(range(4),['Identity','Rewrites','Equivalent (one task)','All controls']);axes[1].set_title('Reference-label false alarms');axes[1].set_xlabel('Fraction flagged (lower agrees with reference labels)')
for ax in axes:
 ax.set_xlim(-.03,1.03);ax.invert_yaxis();ax.grid(True,alpha=.25);ax.legend(loc='best',title='M2 gold / M1 no gold')
fig.suptitle('12-03-2026 — Exp 51: Astra high / Codex CLI, no tools, no DT\n314 frozen specs; task-clustered 95% intervals; missing forecasts conservative',fontsize=11)
p=E/'results/figures';p.mkdir(exist_ok=True)
for ext in ['png','pdf']:fig.savefig(p/f'astra_reference_label_rates.{ext}',dpi=180)
plt.close(fig)
print('12-03-2026 figures rendered from analysis.json; both axes grid(True)')
